import MonitorTraceBits
import AddressWirePhysical
import StructControlBits

/-! Amplitude-level action of each printed transfer, with an arbitrary
spectator header and address buses. No assumption of basis-state inputs
or of zero contents on the destination interval is needed. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly
open AddressWire (Space Bus Instr run compile run_append compile_append)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n x y q : ℕ}
variable (h : Tape p) (T : Table p) (ψ : State (Space p (w+1))) (m : Bus p) (d : Header p)
    (r : Bits (w+1))

theorem copy_at (apart : wire w x ≠ wire w y) :
    gate h T (run (copy p w x y)) ψ (m,d,r) =
      ψ (m,d,cnot (wire w x) (wire w y) r) := by
  change (Local.cx (H:=Header p) (wire w x) (wire w y)).run
    (WithLp.toLp 2 fun i => ψ (m,i)) (d,r) = _
  rw [Structural.Control.cx _ _ apart]
  cases he : r (wire w x) <;>
    simp [he,cnot,Structural.Control.invert,Local.flip]

theorem lane_at (s : Bool) (apart : wire w x ≠ wire w y) :
    gate h T (run (lane s p w x y)) ψ (m,d,r) =
      ψ (m,d,move s (wire w x) (wire w y) r) := by
  cases s
  · exact copy_at h T ψ m d r apart
  · rw [lane,ite_eq_left rfl,exchange,run_append,run_append,
      LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
      copy_at h T _ m d _ apart,copy_at h T _ m d _ apart.symm,copy_at h T _ m d _ apart]
    rfl

variable (s : Bool) (hx : x+n ≤ w) (hy : y+n ≤ w)
    (disjoint : x+n ≤ y ∨ y+n ≤ x)

include hx hy disjoint in
theorem bank_at :
    gate h T (run (bank s p w x y n)) ψ (m,d,r) =
      ψ (m,d,transfer s x y n r) := by
  induction n generalizing x y ψ with
  | zero => rfl
  | succ n ih =>
    have apart : wire w x ≠ wire w y := by
      intro e
      have ne := congrArg Fin.val e
      rw [wire_val (show x < w by omega),wire_val (show y < w by omega)] at ne
      omega
    rw [bank_cons,run_append,LinearIsometryEquiv.trans_apply,
      ih (x:=x+1) (y:=y+1) _ (by omega) (by omega) (by omega),lane_at _ _ _ _ _ _ s apart,transfer]

variable (c : Coins p q)

theorem bank_compile (w x y n : ℕ) :
    (compile c (bank s p w x y n)).run T =
      gate (PrivateCoins.eval c) T (run (bank s p w x y n)) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have same : (compile c (lane s p w x y)).run T =
        gate (PrivateCoins.eval c) T (run (lane s p w x y)) := by cases s <;> rfl
    rw [bank_cons,compile_append,run_append,same,ih]

include hx hy disjoint in
theorem bank_physical :
    (compile c (bank s p w x y n)).run T ψ (m,d,r) =
      ψ (m,d,transfer s x y n r) := by
  rw [bank_compile]
  exact bank_at _ T ψ m d r s hx hy disjoint

def flips (w x : ℕ) (xs : List ℕ) (r : Bits (w+1)) :=
  xs.foldr (fun i v => Local.flip (wire w (x+i)) v) r

theorem start_at (x : ℕ) (xs : List ℕ) :
    gate h T (run (start p w x xs)) ψ (m,d,r) = ψ (m,d,flips w x xs r) := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons i xs ih =>
    rw [start,List.flatMap_cons,← start,run_append,LinearIsometryEquiv.trans_apply,ih]
    rfl

theorem start_compile (w x : ℕ) (xs : List ℕ) :
    (compile c (start p w x xs)).run T = gate (PrivateCoins.eval c) T (run (start p w x xs)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [start,List.flatMap_cons,← start,compile_append,run_append,ih]
    rfl

theorem start_physical (x : ℕ) (xs : List ℕ) :
    (compile c (start p w x xs)).run T ψ (m,d,r) = ψ (m,d,flips w x xs r) := by
  rw [start_compile,start_at]

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
