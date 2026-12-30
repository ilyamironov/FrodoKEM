import DispatchScript
import MonitorWork

/-! A bound from the sizes of the synchronized primitives to the
assembled monitor, including the forward and reverse sweeps. -/
namespace Frodo.Security.SeedOnly.PrivateCoins.Dispatch
open QuantumPuncture.Rewind Simulation Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
variable {p : Profile} {Y K : Type} [Fintype Y] [Fintype K] {r q : ℕ}

def size : Dispatch p Y K r → ℕ
  | .common a => a.leaves
  | .enable _ _ => 1
  | .seq a b => size a + size b
  | .inverse a => size a

theorem compile_size (d : Dispatch p Y K r) (code : Y ↪ (Fin r → Bool)) :
    (d.compile code).leaves = d.size := by
  induction d with
  | common a => exact a.weighted_reserve Y 1 1 1
  | enable => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse _ ih => exact ih

structure Schedule.Small (d : Schedule p Y K r q) (startup : Program p (Y × K)) (n : ℕ) : Prop where
  boot : startup.leaves + d.first.size ≤ n
  decide : d.decide.size ≤ n
  body : ∀ i, (d.body i).before.size ≤ n ∧ (d.body i).test.size ≤ n ∧ (d.body i).oracle.size ≤ n

theorem Schedule.bounded (d : Schedule p Y K r q) (code : Y ↪ (Fin r → Bool))
    (initial : Y × K) (startup : Program p (Y × K)) (b : Budget)
    {n : ℕ} (small : d.Small startup n) :
    Wire.BoundedMonitor (budget b q n (r + Storage.bits K))
      ((d.emit code initial startup).compile q) := by
  apply Script.bounded _ _ _ _ (d.length code initial startup) _ (width K code)
  constructor
  · change startup.leaves + (d.first.compile code).leaves ≤ n
    rw [compile_size]
    exact small.boot
  · change (d.decide.compile code).leaves ≤ n
    rw [compile_size]
    exact small.decide
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp only [Slot.emit,compile_size]
    exact small.body i

end
end Frodo.Security.SeedOnly.PrivateCoins.Dispatch
