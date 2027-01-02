import StructPortRoutePins
import StructPortRouteLayer

/-! The explicit split and merge passes on the compressed database.
Split computes the visible cell and sorted remainder. Merge XORs the
original register away. Both return all temporary wires to zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
variable {H : Type} {q a b c : ℕ}

def split (q a b c : ℕ) :
    Layer (splitFormula q a b) (width q a b c) (routeBudget q a b) where
  src j := ix q a b c (Sum.elim key (Sum.elim blank tab) j)
  dst j := ix q a b c (part j)
  tmp j := ix q a b c (tmp j)
  apart := by rintro j (i | (i | i)) <;> simp [key,blank,tab,part]
  away := by rintro (i | (i | i)) j <;> simp [key,blank,tab,tmp]
  far := by simp [part,tmp]
  inj := by simp [tmp,Function.Injective]
  bound := (Nat.le_add_right _ _).trans (routing_bound q a b)

def merge (q a b c : ℕ) :
    Layer (mergeFormula q a b) (width q a b c) (routeBudget q a b) where
  src j := ix q a b c (Sum.elim key part j)
  dst j := ix q a b c (tab j)
  tmp j := ix q a b c (tmp j)
  apart := by rintro j (i | i) <;> simp [key,part,tab]
  away := by rintro (i | i) j <;> simp [key,part,tmp]
  far := by simp [tab,tmp]
  inj := by simp [tmp,Function.Injective]
  bound := (Nat.le_add_left _ _).trans (routing_bound q a b)

def path (H : Type) (q a b c : ℕ) := (split q a b c).emit H ++ (merge q a b c).emit H

theorem path_budget (H : Type) (q a b c w : ℕ) :
    (path H q a b c).length ≤ 78 * routeBudget q a b ∧
    cost w (path H q a b c) ≤ 78 * routeBudget q a b := by
  have x := (split q a b c).budget H w
  have y := (merge q a b c).budget H w
  have z := Nat.mul_le_mul_left 78 (routing_bound q a b)
  rw [routingCost,Nat.mul_add] at z
  rw [path,List.length_append,cost_cat]
  exact ⟨(Nat.add_le_add x.1 y.1).trans z,(Nat.add_le_add x.2 y.2).trans z⟩

variable [Fintype H]

theorem path_action (r : H) (u : Bits a) (v : Bits c) (t : TBits q a b) (s : PBits q a b)
    (ψ : State (Core H (width q a b c))) :
    let out := move u (t,s)
    chain (path H q a b c) ψ (label r u v out.1 out.2) = ψ (label r u v t s) := by
  have x := (split q a b c).action (Sum.elim u (Sum.elim (fun _=>false) t)) (label r u v t)
    (by
      intro y; funext i; rcases i with i | (i|i)
      all_goals rw [Function.comp_apply]; simp only [split,at_ix]; rfl)
    (by intro y i; simp only [split,at_ix]; rfl)
    (put_part r u v t) s ψ
  let s' := copied (splitFormula q a b) (Sum.elim u (Sum.elim (fun _=>false) t)) s
  have y := (merge q a b c).action (Sum.elim u s') (fun k => label r u v k s')
    (by
      intro y; funext i; rcases i with i | i
      all_goals rw [Function.comp_apply]; simp only [merge,at_ix]; rfl)
    (by intro y i; simp only [merge,at_ix]; rfl)
    (fun k => put_tab r u v k s') t (chain ((split q a b c).emit H) ψ)
  intro out
  rw [path,chain_cat,LinearIsometryEquiv.trans_apply]
  exact y.trans x

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
