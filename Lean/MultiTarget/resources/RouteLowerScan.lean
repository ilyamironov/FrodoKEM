import RouteRefines

/-! The final readout alone must pay for every distinct live accepting
label, even when all the steps before it are empty. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Lower
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

private theorem ins_min (l : Ops p w) : l.length ≤ (Assembler.ins l).length := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih =>
    have one : 1 ≤ (Assembler.instruction g).length := by
      cases g with
      | tap => simp [Assembler.instruction,Assembler.issue]
      | drive s => cases s <;> simp [Assembler.instruction,Assembler.issue]
      | shared | privateHash => exact Nat.le_succ _
      | localGate g => cases g <;> simp [Assembler.instruction,Assembler.issue]
    rw [Assembler.ins,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add one ih

theorem tail_min (l : Assembler.Listing p w) : l.tail.length ≤ (Assembler.emit l).length := by
  have le := ins_min l.tail
  simp only [Assembler.emit,List.length_append]
  omega

open Physical.HeaderGate in
private theorem scan_min {A : Type} (ys : List (Reg A n)) : ys.length ≤ (scan ys).length := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih =>
    change (y :: ys).length ≤ (get (Function.Embedding.refl _) y (0 : Fin 1) ++ scan ys).length
    rw [List.length_cons,List.length_append,Physical.HeaderGate.get,Physical.HeaderGate.matchFrame,List.length_append,List.length_append,
      List.length_singleton]
    omega

theorem detector_min (E : Finset (Register p n)) : E.card ≤ (Detect.detector E).length := by
  rw [Detect.detector,Physical.HeaderGate.physical,List.length_map]
  simpa only [Finset.length_toList] using scan_min E.toList

theorem event_min {X : Type} [Fintype X] (E : Loader.Mem p → Finset (Register p (w+1)))
    (s : Bits (MatrixOracle.slots p)) (x : X ↪ Register p (w+1))
    (h : ∀ i, x i ∈ E (Fetch.memory (MatrixOracle.index p) s)) :
    Fintype.card X ≤ (check E).length := by
  let v := Fetch.view p (MatrixOracle.slots p) w
  let S := Place.eventSet v (fun d => E (Fetch.memory (MatrixOracle.index p) d))
  let f : X ↪ ↥S := {
    toFun := fun i => ⟨v (s,x i),by simp [S,Place.eventSet,h]⟩
    inj' := by
      intro i j eq
      have a : v (s,x i) = v (s,x j) := congrArg Subtype.val eq
      exact x.injective (congrArg Prod.snd (v.injective a)) }
  have le : Fintype.card X ≤ S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding f
  exact le.trans (detector_min S)

theorem accept_min {X I : Type} [Fintype X] [Fintype I] {wt : I → ℕ} {B : ℕ}
    (L : Layout wt B (Register p (w+1))) (P : I → Prop)
    (E : Loader.Mem p → Finset (Register p (w+1))) (s : Bits (MatrixOracle.slots p))
    (eq : E (Fetch.memory (MatrixOracle.index p) s) = accept L P)
    (x : X ↪ I) (small : ∀ i, wt (x i) ≤ B) (yes : ∀ i, P (x i)) :
    Fintype.card X ≤ (check E).length := by
  let f : X ↪ Register p (w+1) :=
    ⟨fun i => L.label (x i), fun i j h =>
      x.injective (L.faithful _ _ (small i) (small j) h)⟩
  apply event_min E s f
  intro i
  rw [eq,accept]
  exact (markedImage_iff L _ _ (small i)).mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes i⟩)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Lower
