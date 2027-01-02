import LowGuard

/-! The bounded sparse table on the physical board agrees with a shorter
    table once its capacity already covers every possible address. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open FreeDetect (Port clear)
open Physical.Suffix
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
def limit (p : Profile) := Fintype.card (Derive p)
def count (p : Profile) (q : ℕ) := min (2*(q+q)) (limit p)

theorem count_le (p : Profile) (q : ℕ) : count p q ≤ 2*(q+q) := min_le_left ..
theorem count_bound (p : Profile) (q : ℕ) : count p q ≤ limit p := min_le_right ..

theorem width_le (p : Profile) (q : ℕ) : tableWidth p (addressWidth p) (count p q) ≤ tableWidth p (addressWidth p) (2*(q+q)) :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (count_le p q) _)

theorem length_le (p : Profile) (r : DB (Derive p) (Seed p)) :
    (QuantumSparseStorage.encode r).val.length ≤ limit p := by
  change (QuantumSparseStorage.rows r).length ≤ Fintype.card (Derive p)
  rw [QuantumSparseStorage.rows_length]
  exact Finset.card_le_univ _

theorem cost_clip {w d : ℕ} (q : ℕ) (x : Physical.Label p w d) {k : ℕ}
    (h : Physical.cost p w d x ≤ 2*(q+q)+k) :
    Physical.cost p w d x ≤ count p q+k := by
  have hh : Physical.cost p w d x ≤ limit p :=
    length_le p (Control.visible _ _ d x).2.2
  unfold count
  omega

theorem table_small (p : Profile) (q : ℕ) (r : DB (Derive p) (Seed p))
    (i : Fin (tableWidth p (addressWidth p) (count p q))) :
    rowBank (BitRecord.Select.direct p) (2*(q+q)) r ((tableIndex (2*(q+q)) (addressWidth p) (8*p.seedSEBytes)).symm (Fin.castLE (width_le p q) i)) =
      rowBank (BitRecord.Select.direct p) (count p q) r ((tableIndex (count p q) (addressWidth p) (8*p.seedSEBytes)).symm i) := by
  obtain ⟨⟨n,j⟩,rfl⟩ := (tableIndex (count p q) (addressWidth p) (8*p.seedSEBytes)).surjective i
  let n' := Fin.castLE (Nat.add_le_add_right (count_le p q) 2) n
  have eq : Fin.castLE (width_le p q) (tableIndex (count p q) (addressWidth p) (8*p.seedSEBytes) (n,j)) =
      tableIndex (2*(q+q)) (addressWidth p) (8*p.seedSEBytes) (n',j) := Fin.ext rfl
  rw [eq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem table_rest (p : Profile) (q : ℕ) (r : DB (Derive p) (Seed p))
    (i : Fin (tableWidth p (addressWidth p) (2*(q+q)))) (hi : tableWidth p (addressWidth p) (count p q) ≤ i.val) :
    rowBank (BitRecord.Select.direct p) (2*(q+q)) r ((tableIndex (2*(q+q)) (addressWidth p) (8*p.seedSEBytes)).symm i) = false := by
  have short : count p q = limit p := by
    have hs : count p q ≠ 2*(q+q) := by
      intro h
      rw [h] at hi
      exact (Nat.not_le_of_gt i.isLt) hi
    unfold count at *
    omega
  obtain ⟨⟨n,j⟩,rfl⟩ := (tableIndex (2*(q+q)) (addressWidth p) (8*p.seedSEBytes)).surjective i
  have bound : count p q + 2 ≤ n.val := by
    by_contra! h
    let m : Fin (count p q+2) := ⟨n.val,h⟩
    exact Nat.not_le_of_gt (tableIndex (count p q) (addressWidth p) (8*p.seedSEBytes) (m,j)).isLt hi
  have absent : (QuantumSparseStorage.encode r).val.length ≤ n.val := by
    have h := length_le p r
    omega
  simp only [Equiv.symm_apply_apply,rowBank,QuantumSparseStorage.SlotGates.packed,List.getElem?_eq_none absent]
  rcases j with j | (j | j) <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
