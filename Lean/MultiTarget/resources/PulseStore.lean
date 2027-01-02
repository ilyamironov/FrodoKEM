import PulseFamily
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

/-! A record can depend on the response register or on extraction from
the sparse database. The relevant coordinates exclude the work and log
bits. Enumerating decoded values here costs a constant per fixed profile. -/
abbrev Payload (p : Profile) := Bits (MatrixOracle.slots p) × Field p × DB (Derive p) (Seed p)
abbrev Point (p : Profile) (q : ℕ) :=
  Fin (MatrixOracle.slots p) ⊕ Fin (8*p.secBytes) ⊕ Fin (Stage.db p q)
def take (x : Bits (MatrixOracle.slots p)) (a : Base p w) : Payload p :=
  (x,a.1,a.2.2)

def payload (h : Tape p) (T : Table p) (x : Label p w n) :=
  take (Fetch.saved (MatrixOracle.index p) h T) (Control.visible _ _ n x)

def packed (q : ℕ) (a : Payload p) : Point p q → Bool
  | .inl i => a.1 i
  | .inr (.inl i) => offset (bytes _ (Stage.blank p)) (bytes _ a.2.1) i
  | .inr (.inr i) => rowBank (canonical p) (2*(q+q)+Fintype.card (Derive p)) a.2.2
      ((tableIndex _ _ _).symm i)

def pick (p : Profile) (w q k : ℕ) : Point p q ↪ Fin (rawWidth p w q k) := by
  let tab := Stage.down (2*q*entryWidth p w + k) (.refl (Fin (Stage.db p q)))
  let aux := Stage.down 1 (Stage.up 1 (Stage.two (.refl (Fin (8*p.secBytes))) tab))
  exact Stage.two (.refl (Fin (MatrixOracle.slots p))) (Stage.up (Source.Translate.width p w) aux)

theorem picked (h : Tape p) (T : Table p) (x : Label p w (2*q)) :
    (rawFrame h T w q k x).2 ∘ pick p w q k = packed q (payload h T x) := by
  funext i
  rcases i with i|i|i <;>
    simp only [rawFrame,baseLayout,Physical.layout,pick,Stage.down_eq,Stage.up_eq,Stage.two_left,
      Stage.two_right,Function.Embedding.refl_apply,Fetch.view,Equiv.coe_fn_mk,label,extras,
      low,high,Function.comp_apply,packed,payload,take,Stage.blank]

theorem unique (q : ℕ) : Function.Injective (packed (p:=p) q) := by
  rintro ⟨a,b,d⟩ ⟨a',b',d'⟩ eq
  have h₁ : a = a' := funext fun i => congrFun eq (.inl i)
  have h₂ : b = b' :=
    (bytes _).injective (offset_eq (bytes _ (Stage.blank p)) _ _
      (funext fun i => congrFun eq (.inr (.inl i))))
  let r := 2*(q+q)+Fintype.card (Derive p)
  have h₃ : rowBank (canonical p) r d = rowBank (canonical p) r d' := by
    funext i
    have e := congrFun eq (.inr (.inr (tableIndex r _ _ i)))
    simp only [packed,r,Equiv.symm_apply_apply] at e
    exact e
  have bound (t : DB (Derive p) (Seed p)) :
      SparseDB.right SparseDB.weight ((),Source.blank p 0 false,t) ≤ r :=
    (StructPort.Measured.count (Source.blank p 0 false,t)).trans (Nat.le_add_left _ _)
  have eq' := SparseDB.packBase_inj (canonical p) (SparseDB.seedBits p) r _ _
    (bound d) (bound d') (Prod.ext rfl (Prod.ext rfl h₃))
  exact Prod.ext h₁ (Prod.ext h₂ (congrArg (fun a => a.2.2) eq'))

def check (q : ℕ) (a : Payload p) (_ : Unit) : Expr (Point p q) :=
  eqBit (anyOf (fun j => eqBit (.var j) (!(packed q a j)))) false

theorem check_ok (a v : Payload p) :
    Hardware.eval (check q a) (packed q v) () = decide (v = a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Hardware.eval,check,eqBit,Expr.eval,decide_eq_true_eq,decide_eq_true_eq,← (unique q).eq_iff,
    Bool.eq_false_iff,ne_eq,any_eval,not_exists,funext_iff]
  apply forall_congr'
  intro i
  exact (not_congr decide_eq_true_iff).trans (by
    change (¬ packed q v i = !packed q a i) ↔ packed q v i = packed q a i
    cases packed q v i <;> cases packed q a i <;> decide)

def price (p : Profile) (q : ℕ) := 2 * (Fintype.card (Point p q)*2+1)+1

theorem check_cost (a : Payload p) : layerCost (check q a) ≤ price p q := by
  rw [layerCost,Fintype.sum_unique,clean_cost]
  unfold check price
  simp only [eqBit, Expr.size,add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (any_size _ (d:=1) (fun _ => le_rfl)) 1)) 1

end Store
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
