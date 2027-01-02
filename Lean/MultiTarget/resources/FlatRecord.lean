import FlatOrder
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates QuantumSparseStorage.Reversible
open QuantumPuncture Structural.Control
open StructPort.Route (Layer)
open private QuantumSparseStorage.SlotGates.xorAt from SecurityProofs.Quantum.SparseSlotAccess
open Frodo Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {H : Type} {m b d : ℕ}
open BitRecord
def maskList (H : Type) (f : Format m b) (i : Fin d) :=
  (List.finRange b).flatMap ((applyMask f i).issue H)

theorem record_budget (H : Type) (f : Format m b) (i : Fin d) (w : ℕ) :
    (record H f i).length ≤ gateBound b ∧ cost w (record H f i) ≤ gateBound b := by
  have t := (mark f i).budget H w
  have u := (applyMask f i).budget_list (List.finRange b) (List.nodup_finRange _) (by simp) H w
  rw [flag_cost] at t
  rw [mask_cost] at u
  simp only [record,List.length_append,cost_cat,gateBound]
  omega

variable [Fintype H]

private theorem mask_sorted (f : Format m b) (i : Fin d) (r : H) (x : Bits m)
    (v : Fin d → Bits b) (ψ : State (Core H (span m b d))) :
    let z := test (render f x) (v i)
    let y := Equiv.swap (BitRecord.zero b) (render f x) (v i)
    Structural.Control.chain (maskList H f i) ψ (frame r x (Function.update v i y) (fun _ => z)) =
      ψ (frame r x v (fun _ => z)) := by
  intro z y
  have h := (applyMask f i).action_list (List.finRange b) (List.nodup_finRange _) (by simp) (Sum.elim x (fun _ => z))
    (fun t => frame r x (Function.update v i t) (fun _ => z))
    (by intro t; funext j; cases j <;> simp [applyMask,BitRecord.wire])
    (by intro t j; simp [applyMask,BitRecord.wire])
    (put_row r x v (fun _ => z) i) (v i) ψ
  rw [copied_eval,Function.update_eq_self] at h
  have he : QuantumSparseStorage.SlotGates.xorAt (v i) (fun j => (BitRecord.mask f j).eval (Sum.elim x (fun _ => z))) = y := by
    simp only [BitRecord.mask,NormalForm.BitCircuit.Expr.eval,Sum.elim_inr,pick_eval,z,y]
    exact update_swap (render f x) (v i)
  rw [he] at h
  exact h

theorem record_action (f : Format m b) (i : Fin d) (r : H) (x : Bits m)
    (v : Fin d → Bits b) (ψ : State (Core H (span m b d))) :
    let y := Equiv.swap (BitRecord.zero b) (render f x) (v i)
    Structural.Control.chain (record H f i) ψ (frame r x (Function.update v i y) (fun _ => false)) =
      ψ (frame r x v (fun _ => false)) := by
  intro y
  have h₁ := mark_ok f i r x v false ψ
  have h₂ := mask_sorted f i r x v (Structural.Control.chain ((mark f i).emit H) ψ)
  have h₃ := mark_ok f i r x (Function.update v i y) (test (render f x) (v i))
    (Structural.Control.chain ((mark f i).emit H ++ maskList H f i) ψ)
  simp only [Function.update_self,y,test_swap,Bool.xor_self,Bool.false_xor] at h₁ h₃
  change Structural.Control.chain ((mark f i).emit H ++ maskList H f i ++ (mark f i).emit H) _ _ = _
  rw [chain_cat,LinearIsometryEquiv.trans_apply]
  refine h₃.trans ?_
  rw [chain_cat,LinearIsometryEquiv.trans_apply]
  exact h₂.trans h₁

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
