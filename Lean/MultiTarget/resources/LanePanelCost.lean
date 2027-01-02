import LanePanelLast
import RouteEmbedCost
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
open private Placement.no_calls from RouteEmbedCost

theorem dagger_weight (xs : List (Op p w)) (v x : ℕ) :
    (block (daggerBlock xs)).weighted v x 0 = (block xs).weighted v x 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [daggerBlock,List.reverse_cons,List.map_append,List.map_singleton,Placement.cat_calls,
      ← daggerBlock,ih,Nat.add_comm]
    change (a.dagger.lower.weighted v x 0 + 0) + _ = _
    rw [Nat.add_zero]
    cases a <;> rfl

private theorem exchange_weight (r : Item p → Register p (size p)) (v x : ℕ) :
    (block (BitSparse.Packed.exchange start r Finset.univ.toList)).weighted v x 0 = 0 := by
  rw [BitSparse.Packed.exchange,Placement.cat_calls,Placement.cat_calls]
  have mid := Placement.no_calls HeaderGate.Atom.lower
    (BitSparse.Packed.swaps start r Finset.univ.toList) v x
  change 0 + (block (HeaderGate.physical _)).weighted v x 0 + 0 = 0
  simpa only [Nat.zero_add,Nat.add_zero,HeaderGate.physical] using mid

theorem prepare_weighted (p : Profile) (v x : ℕ) :
    (block (prepare p)).weighted v x 0 = 0 := exchange_weight ready v x

theorem finish_weighted (p : Profile) (v x : ℕ) :
    (block (finish p)).weighted v x 0 = 2*v := by
  have a : (block (load p)).weighted v x 0 = 0 := exchange_weight setup v x
  rw [finish,Placement.cat_calls,Placement.cat_calls,dagger_weight,a,StructPort.hash_cost]
  omega

/-- One transposition per pair of source frame and opcode control. -/
def bound (p : Profile) := (2*2^Source.frameWidth p)*(17*size p+15)

private theorem exchange_cost (r : Item p → Register p (size p)) (t : ℕ) :
    let xs := BitSparse.Packed.exchange start r Finset.univ.toList
    xs.length ≤ bound p+2 ∧ blockPhysical t xs ≤ bound p*localRate (portWidth p)+3 := by
  have card := Fintype.card_le_of_injective _ (Source.frameCode p).injective
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at card
  have pairs : Fintype.card (Item p) ≤ 2*2^Source.frameWidth p := by
    unfold Item
    rw [Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ card
  obtain ⟨len,time⟩ := BitSparse.Packed.exchange_bound start r Finset.univ.toList t
  rw [Finset.length_toList,Finset.card_univ] at len time
  exact ⟨len.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ pairs) _),
    time.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pairs)) _)⟩

theorem prepare_cost (p : Profile) (t : ℕ) :
    (prepare p).length ≤ bound p+2 ∧
    blockPhysical t (prepare p) ≤ bound p*localRate (portWidth p)+3 :=
  exchange_cost ready t

theorem finish_cost (p : Profile) (t : ℕ) :
    (finish p).length ≤ 2*(bound p+2) + BitLinear.gates (p.secBytes*8)+2 ∧
    blockPhysical t (finish p) ≤ 2*(bound p*localRate (portWidth p)+2) +
      BitLinear.gates (p.secBytes*8)+2*(Op.privateHash (p:=p) (w:=width p)).physical t+1 := by
  obtain ⟨l,c⟩ : (load p).length ≤ bound p+2 ∧
      blockPhysical t (load p) ≤ bound p*localRate (portWidth p)+3 :=
    exchange_cost setup t
  have d := dagger_cost t (load p)
  have m := StructPort.hash_physical p (enabled p) t
  constructor
  · simp only [finish,List.length_append,daggerBlock,List.length_map,List.length_reverse,
      StructPort.hash_length]
    omega
  · simp only [finish,blockPhysical,List.map_append,List.sum_append] at c d m ⊢
    omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
