import PhysLayout
import Mathlib.Data.Finset.Sort

/-! # Fixed addressing and initialization

For a supplied order, addresses are the unsigned ranks in that order.
The concrete profile may instead directly use SlotGates.profileAddress.
The initial basis state has all deferred records, seed slots, response
and scratch wires cleared. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open Source.Translate SparseDB
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a H h q k : ℕ}

def ascending (I : Type) [LinearOrder I] [Fintype I] {a : ℕ} (e : I ≃ Fin (2^a)) :
    Address I a :=
  let f := (Fintype.orderIsoFinOfCardEq I
    ((Fintype.card_congr e).trans (Fintype.card_fin _))).symm
  ⟨fun x => BitVec.ofFin (f x),fun x y => by
    change decide (f x < f y) = _
    exact decide_eq_decide.mpr f.lt_iff_lt⟩

def canonical (p : Profile) [LinearOrder (Derive p)] : Address (Derive p) (addressWidth p) :=
  ascending (Derive p) (addressIndex p)

private theorem cast_zero {i j : ℕ} (h : i = j) :
    Equiv.cast (congrArg Bits h) (fun _ => false) = fun _ => false := by
  subst h
  rfl

theorem split_zero (p : Profile) :
    Source.Translate.split p (fun _ => false) = (fun _ => false,fun _ => false) := by
  apply concat.injective
  simp only [Source.Translate.split,Equiv.trans_apply,Equiv.apply_symm_apply,concat_zero]
  exact cast_zero (show Figure5QuantumCPA.width p = p.secBytes*8 + spill p by
    unfold Figure5QuantumCPA.width spill
    ring)

theorem blank_reorder (p : Profile) (w : ℕ) :
    reorder p w (Source.blank p w false) = initial p _ := by
  simp only [reorder,Equiv.trans_apply,Source.view,extend,divide,Source.blank,initial,
    Equiv.coe_fn_mk,split_zero,ite_self,concat_zero]

variable [LinearOrder (Derive p)]
variable (w : ℕ) (cx : Address (Derive p) a) (q k : ℕ) (m₀ : Field p)

theorem flat_blank :
    (flat w cx q k m₀).label (m₀,Source.blank p w false,fun _ => none) = initial p _ := by
  rw [flat_label,blank_reorder,aux_zero]
  simp only [initial,concat_zero]

theorem records_blank (y₀ : Entry p w) (v : Base p w) (H h : ℕ) :
    records y₀ H (h:=h) (Prep.start y₀ v h) = fun _ => false := by
  funext i
  simp only [records,history_start,offset_zero]

theorem visible_start {I Y : Type} (y : Y) (v : I) (h : ℕ) :
    Control.visible I Y h (Prep.start y v h) = v := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih

theorem start_label (y₀ : Entry p w) (cap : h ≤ H) (z : Source.Wires p w) :
    (layout cx q H k m₀ y₀ cap).label (Prep.start y₀ (m₀,z,fun _ => none) h) =
      ((reorder p w z).1,concat ((reorder p w z).2,fun _ => false)) := by
  simp only [layout,label,visible_start,rowBank,Prep.empty_packed]
  have hv := records_blank w y₀ (m₀,z,fun _ => none) H h
  rw [hv,extras_zero]

theorem start_blank (y₀ : Entry p w) (cap : h ≤ H) :
    (layout cx q H k m₀ y₀ cap).label
      (Prep.start y₀ (m₀,Source.blank p w false,fun _ => none) h) = initial p _ := by
  rw [start_label,blank_reorder]
  simp only [initial,concat_zero]

end
end Frodo.Security.SeedOnly.UniformGate.Physical
