import LanePanel
import SynthHashPiece
import UniformAdjoint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}
open MatrixOracle.Fetch Source.Translate
open Figure5LimitedEncoding (bits)
open Physical.Suffix NormalForm.BitCircuit
open Coherent.Synth (tag conditional)

def loaded (e : Bool) (x : Register p (spill p)) : Register p (size p) :=
  (x.1,concat (concat (fun _ => false,x.2),concat (fun _ => e,
    concat (fun _ => false,concat (fun _ => false,Route.pad (e && tag true x.1.2.1)
      (fun _ => false))))))

def setup (x : Item p) := loaded x.1 (divide p x.2)

theorem setup_inj (p : Profile) : Function.Injective (setup (p:=p)) := by
  rintro ⟨e,x⟩ ⟨f,y⟩ h
  simp only [setup,loaded,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact Prod.ext (congrFun h.2.2.1 0) ((divide p).injective (Prod.ext h.1 h.2.1.2))

theorem disjoint_setup (x y : Item p) : start x ≠ setup y := by
  intro h
  simp only [start,setup,loaded,data,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  have bad := congrFun h.2.2.2 (Fin.natAdd (bits p) (Fin.natAdd (addressWidth p)
    (Route.addr (spill p) (.inr (.inr 0)))))
  simp only [high,Route.pad,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] at bad
  contradiction

def load (p : Profile) : List (Op p (width p)) :=
  BitSparse.Packed.exchange start setup Finset.univ.toList

def enabled (p : Profile) : Fin (width p) :=
  HeaderGate.address 1 (size p+3)
    (Fin.natAdd (raw p) (Fin.natAdd 1 (Fin.natAdd (bits p) (Fin.natAdd (addressWidth p)
      (Route.addr (spill p) (.inr (.inr 1)))))))

def placed (e : Bool) (x : Register p (spill p)) :=
  BitSparse.Packed.pad (loaded e x) false

theorem load_ok (h : Tape p) (T : Table p) (e : Bool) (f : Source.Frame p) :
    Pull h T (load p) (input e f) (placed e (divide p f)) :=
  BitSparse.Packed.exchanged h T _ _ (start_inj p) (setup_inj p) disjoint_setup _
    (Finset.nodup_toList _) (e,f) (by simp)

theorem test (e : Bool) (x : Register p (spill p)) :
    (placed e x).2 (enabled p) = (e && tag true x.1.2.1) := by
  simp only [placed,BitSparse.Packed.pad,HeaderGate.pack,enabled,HeaderGate.packed,
    HeaderGate.address,HeaderGate.lo,loaded,high,Route.pad,Function.comp_apply,
    Equiv.symm_apply_apply,Sum.elim_inr]
  rfl

variable (h : Tape p) (T : Table p)

def action (e : Bool) (x : Register p (spill p)) :=
  if e then conditional h true x else x

theorem ask (e : Bool) (x : Register p (spill p)) :
    Pull h T (askHash p (enabled p)) (placed e x) (placed e (action h e x)) := by
  have step := StructPort.hash_ok h T (enabled p) x.1.2.1 x.1.1 x.1.2.2 (placed e x).2
  rw [test] at step
  unfold action conditional
  cases e <;> cases he : tag true x.1.2.1 <;> simp only [he,Bool.true_and,
    Bool.false_and,Bool.false_eq_true,ite_false,ite_true] at step ⊢ <;> exact step

theorem involution (e : Bool) (x : Register p (spill p)) :
    action h e (action h e x) = x := by
  cases e
  · rfl
  · simp only [action,ite_true,conditional]
    by_cases hit : tag true x.1.2.1 = true
    · simp only [hit,ite_true,WidePort.hashOut,QROM.wordXor_cancel]
    · rw [ite_eq_right hit,ite_eq_right hit]

def finish (p : Profile) : List (Op p (width p)) :=
  load p ++ askHash p (enabled p) ++ daggerBlock (load p)

theorem finish_ok (e : Bool) (y x : Source.Frame p)
    (hy : divide p y = action h e (divide p x)) :
    Pull h T (finish p) (input e y) (input e x) := by
  have pre := load_ok h T e y
  rw [hy] at pre
  have mid := ask h T e (action h e (divide p x))
  rw [involution] at mid
  refine (pre.next mid).next ?_
  intro ψ
  rw [dagger_run]
  have rev := load_ok h T e x ((gate h T (block (load p))).symm ψ)
  rw [LinearIsometryEquiv.apply_symm_apply] at rev
  exact rev.symm

theorem finish_off (f : Source.Frame p) :
    Pull h T (finish p) (input false f) (input false f) :=
  finish_ok h T false f f rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
