import MonitorTrace
import MonitorPass

/-! A controlled T gate on a data wire. The operation computes the
conjunction into the final scratch wire, phases that wire, and uncomputes
the conjunction. The amplitude formula also describes dirty inputs. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open AddressWire (Space Instr)
open AddressWire.Factory (Block)
open PublicGen.Traces (wire_val)
open Structural.Control (ζ)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option warn.classDefReducibility false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n x y : ℕ}

def phaseBit (k b : Bool) : ℂ := if k && b then ζ else 1

def mark (p : Profile) (w x y : ℕ) : Block p w :=
  [.legacy (.localGate (.ccx (PublicGen.Traces.wire w x) (PublicGen.Traces.wire w y) (Fin.last w)))]

def turn (p : Profile) (w : ℕ) : Block p w :=
  [.legacy (.localGate (.t (Fin.last w)))]

def one (p : Profile) (w x y : ℕ) : Block p w :=
  mark p w x y ++ turn p w ++ mark p w x y

variable (h : Tape p) (T : Table p)

private theorem mark_at (hx : x < y) (hy : y < w) (ψ : State (Space p (w+1)))
    (m : AddressWire.Bus p) (a : Header p) (v : Bits (w+1)) :
    gate h T (AddressWire.run (mark p w x y)) ψ (m,a,v) =
      ψ (m,a,if v (PublicGen.Traces.wire w x) && v (PublicGen.Traces.wire w y) then Local.flip (Fin.last w) v else v) := by
  have ne : PublicGen.Traces.wire w x ≠ Fin.last w ∧ PublicGen.Traces.wire w y ≠ Fin.last w ∧ PublicGen.Traces.wire w x ≠ PublicGen.Traces.wire w y := by
    simp only [Ne,Fin.ext_iff,wire_val (hx.trans hy),wire_val hy,Fin.val_last]
    omega
  change (Local.ccx (H:=Header p) (PublicGen.Traces.wire w x) (PublicGen.Traces.wire w y) (Fin.last w)).run
    (WithLp.toLp 2 fun i => ψ (m,i)) (a,v) = _
  rw [Structural.Control.ccx _ _ _ ne]
  cases e : v (PublicGen.Traces.wire w x) && v (PublicGen.Traces.wire w y) <;> simp [Structural.Control.invert]

private theorem turn_at (ψ : State (Space p (w+1)))
    (m : AddressWire.Bus p) (a : Header p) (v : Bits (w+1)) :
    gate h T (AddressWire.run (turn p w)) ψ (m,a,v) = (if v (Fin.last w) then ζ else 1) * ψ (m,a,v) := by
  exact Structural.Control.phase (H:=Header p) (Fin.last w) (WithLp.toLp 2 fun i => ψ (m,i)) (a,v)

theorem one_at (hx : x < y) (hy : y < w) (ψ : State (Space p (w+1)))
    (m : AddressWire.Bus p) (a : Header p) (v : Bits (w+1)) :
    gate h T (AddressWire.run (one p w x y)) ψ (m,a,v) =
      (if xor (v (Fin.last w)) (v (PublicGen.Traces.wire w x) && v (PublicGen.Traces.wire w y)) then ζ else 1) * ψ (m,a,v) := by
  have nx : PublicGen.Traces.wire w x ≠ Fin.last w := by
    simp only [Ne,Fin.ext_iff,wire_val (hx.trans hy),Fin.val_last]; omega
  have ny : PublicGen.Traces.wire w y ≠ Fin.last w := by
    simp only [Ne,Fin.ext_iff,wire_val hy,Fin.val_last]; omega
  rw [one,AddressWire.run_append,AddressWire.run_append,LinearIsometryEquiv.trans_apply,
    mark_at h T hx hy,LinearIsometryEquiv.trans_apply,turn_at,mark_at h T hx hy]
  by_cases e : (v (PublicGen.Traces.wire w x) && v (PublicGen.Traces.wire w y)) = true
  · have hx' : Local.flip (Fin.last w) v (PublicGen.Traces.wire w x) = v (PublicGen.Traces.wire w x) := by simp [Local.flip,nx]
    have hy' : Local.flip (Fin.last w) v (PublicGen.Traces.wire w y) = v (PublicGen.Traces.wire w y) := by simp [Local.flip,ny]
    have hf : Local.flip (Fin.last w) v (Fin.last w) = !(v (Fin.last w)) := by simp [Local.flip]
    simp only [e,ite_true,hx',hy',hf,Local.flip_twice,Bool.xor_true]
  · simp only [Bool.not_eq_true _ |>.mp e,ite_false,Bool.false_eq_true,Bool.xor_false]

theorem one_column (hx : x < y) (hy : y < w)
    (u : Space p (w+1)) (clean : u.2.2 (Fin.last w) = false) :
    gate h T (AddressWire.run (one p w x y)) (Loader.vector u) =
      phaseBit (u.2.2 (PublicGen.Traces.wire w x)) (u.2.2 (PublicGen.Traces.wire w y)) • Loader.vector u := by
  ext ⟨m,a,v⟩
  rw [one_at h T hx hy]
  by_cases e : (m,a,v) = u
  · subst u
    change v (Fin.last w) = false at clean
    simp only [clean,Bool.false_xor,phaseBit,PiLp.smul_apply,smul_eq_mul]
  · simp [Loader.vector,e]

def stripe (p : Profile) (w x y n : ℕ) : Block p w :=
  (List.ofFn fun j : Fin n => one p w (x+j.val) (y+j.val)).flatten

theorem stripe_cons (p : Profile) (w x y n : ℕ) :
    stripe p w x y (n+1) = one p w x y ++ stripe p w (x+1) (y+1) n := by
  simp only [stripe,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Fin.val_succ,Nat.add_zero,
    show ∀ (a : ℕ) (j : Fin n), a+(j.val+1) = a+1+j.val from fun _ _ => by omega]

theorem stripe_column (hx : x < y) (hy : y+n ≤ w) (u : Space p (w+1))
    (clean : u.2.2 (Fin.last w) = false) :
    gate h T (AddressWire.run (stripe p w x y n)) (Loader.vector u) =
      (∏ j : Fin n, phaseBit (u.2.2 (PublicGen.Traces.wire w (x+j.val))) (u.2.2 (PublicGen.Traces.wire w (y+j.val)))) • Loader.vector u := by
  induction n generalizing x y with
  | zero => simp only [Fin.prod_univ_zero,one_smul];rfl
  | succ n ih =>
    rw [stripe_cons,AddressWire.run_append,LinearIsometryEquiv.trans_apply,
      one_column h T hx (by omega) u clean,map_smul,ih (x:=x+1) (y:=y+1) (by omega) (by omega),
      smul_smul,Fin.prod_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,
      show ∀ (a : ℕ) (j : Fin n), a+(j.val+1) = a+1+j.val from fun _ _ => by omega]

theorem stripe_physical {t : ℕ} (c : Coins p t) (w x y n : ℕ) :
    (AddressWire.compile c (stripe p w x y n)).run T =
      gate (PrivateCoins.eval c) T (AddressWire.run (stripe p w x y n)) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [stripe_cons,AddressWire.compile_append,AddressWire.run_append,ih]
    rfl

theorem stripe_length (p : Profile) (w x y n : ℕ) :
    (stripe p w x y n).length = 3*n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [stripe_cons,List.length_append,ih,Nat.mul_succ,Nat.add_comm];rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
