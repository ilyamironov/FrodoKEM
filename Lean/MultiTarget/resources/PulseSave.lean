import PulseCompare
import StageLeaves
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)
open Physical Physical.Suffix QuantumSparseStorage.SlotGates
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
namespace Store

section
variable {Y : Type} [Fintype Y]
open Control
theorem save_row (z : Y) (a b : I → Y) (d : ℕ) (x : Space I Y n)
    (s t : State (Space I Y n))
    (he : a (visible _ _ n x) = b (visible _ _ n x))
    (eq : ∀ y, visible _ _ n y = visible _ _ n x → s y = t y) :
    Pulse.saveAt z a d n s x = Pulse.saveAt z b d n t x := by
  induction n generalizing d with
  | zero => rw [Pulse.saveAt,Pulse.saveAt]; exact eq x rfl
  | succ n ih =>
    cases d with
    | zero =>
      let sw (f : I → Y) := @Equiv.swap _ (Classical.typeDecidableEq _) z
          (f (visible I Y n x.2)) x.1
      have h : sw a = sw b := by
        change a (visible I Y n x.2) = b (visible I Y n x.2) at he
        simp only [sw,he]
      change s (sw a,x.2) = t (sw b,x.2)
      rw [h]
      exact eq (sw b,x.2) rfl
    | succ d =>
      exact ih d x.2 (Control.row s x.1) (Control.row t x.1) he
        (fun y hy => eq (x.1,y) hy)
end

def gates (p : Profile) (w q : ℕ) := Fintype.card (Payload p) *
  (extraGates p q + 15*RoutedGate.bound p w + extraGates p q)

def saved (q d : ℕ) (f : Payload p → Entry p w)
    (mem : entryWidth p w + 3 ≤ k) (cmp : extraBits p q ≤ k) :
    {gs : Pad p (rawWidth p w q k) // gs.length ≤ gates p w q ∧
      ∀ h T, Along (fun x => Detect.extend (rawFrame h T w q k x))
        (Pulse.saveAt (Stage.empty p w) (fun x => f (take (Fetch.saved (MatrixOracle.index p) h T) x))
          d (2*q)) (exec gs)} := by
  let gs := fun v : Payload p => (Stage.constantCode q d mem (f v)).val
  have good (v : Payload p) := (Stage.constantCode q d mem (f v)).property
  let test := fun v : Payload p => compare v w q k cmp
  let body := fun v : Payload p => Pulse.saveAt (I:=Base p w) (Stage.empty p w)
    (fun _ => f v) d (2*q)
  refine ⟨circuit test gs Finset.univ.toList,?_,?_⟩
  · have h := Switch.length test gs Finset.univ.toList (fun v => compare_le v w q k cmp)
      (fun v => (good v).1)
    rw [Finset.length_toList,Finset.card_univ] at h
    exact h
  intro h T
  refine mux test gs (rawFrame h T w q k) (payload h T) body
    (fun v => by
      convert compare_ok v w q k cmp h T using 2
      exact Bool.eq_iff_iff.mpr (by simp)) (fun v => (good v).2 h T) ?_ _ ?_
  · intro x s t eq
    refine save_row _ _ _ d x s t rfl ?_
    intro y hy
    exact eq y (congrArg (take _) hy)
  · intro x s
    exact save_row _ _ _ d x s s rfl (fun _ _ => rfl)

def minimum (p : Profile) (w q : ℕ) := entryWidth p w + 3 + extraBits p q
def need (p : Profile) (w q : ℕ) :=
  minimum p w q + (rawWidth p w q (minimum p w q) + 4)

def selectValue (j : Fin u) (ct : Source.Cipher p) (w : ℕ) (v : Payload p) : Entry p w :=
  .inl (.inr (Transport.select (Stage.context z (Routed.Joint.env p v.1).1 (Routed.Joint.env p v.1).2) j ct.1 ct.2
    (Source.blank p w false,v.2.2)))

theorem select_eq (j : Fin u) (ct : Source.Cipher p) (h : Tape p) (T : Table p) (x : Base p w) :
    selectValue z j ct w (take (Fetch.saved (MatrixOracle.index p) h T) x) =
      Sum.inl (Sum.inr (Transport.select (Stage.context z h T) j ct.1 ct.2 x.2)) := by
  simp only [selectValue,take,saved_eq]
  rfl

end Store
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
