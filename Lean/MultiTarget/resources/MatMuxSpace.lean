import MatMuxCost
import MatRowCache

/-! # Width of the matrix cache and reversible assembly

The cache holds one matrix per registered key. The two additional
banks allocate an address and a response for every possible query.
The lower bound counts response bits alone. All widths concern basis
encodings and exclude workspace internal to a fixed unitary block. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Loader
open Frodo QuantumPuncture Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem product_bits (X Y : Type) [Fintype X] [Fintype Y] :
    Storage.bits (X × Y) ≤ Storage.bits X + Storage.bits Y := by
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

def bankBits (X : Type) [Fintype X] (b : ℕ) :=
  Fintype.card X * (Storage.bits X + b)

theorem bank_bits (X : Type) [Fintype X] [DecidableEq X] (b : ℕ) :
    Storage.bits (Bank X b) ≤ bankBits X b := by
  apply Nat.clog_le_of_le_pow
  rw [bank_size,bankBits,Nat.mul_comm (Fintype.card X) (Storage.bits X+b),pow_mul,pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card X))) _

def memBits (p : Profile) :=
  bankBits (Shared.Address p) (rowBits p) +
    bankBits (Figure5QuantumCPA.Addr p) (p.secBytes*8)

theorem mem_bits (p : Profile) : Storage.bits (Mem p) ≤ memBits p :=
  (product_bits _ _).trans (Nat.add_le_add (bank_bits _ _) (bank_bits _ _))

private theorem responses (X : Type) [Fintype X] [DecidableEq X] (b : ℕ) :
    2 ^ (Fintype.card X * b) ≤ Fintype.card (Bank X b) := by
  rw [bank_size, Nat.mul_comm (Fintype.card X) b, pow_mul]
  by_cases hz : Fintype.card X = 0
  · simp [hz]
  · exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)) _

theorem mem_lower (p : Profile) :
    Fintype.card (Shared.Address p) * rowBits p +
      Fintype.card (Figure5QuantumCPA.Addr p) * (p.secBytes*8) ≤ Storage.bits (Mem p) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine le_trans ?_ (Nat.le_pow_clog (by decide) (Fintype.card (Mem p)))
  rw [pow_add,Fintype.card_prod]
  exact Nat.mul_le_mul (responses _ _) (responses _ _)

theorem register_bits (p : Profile) (w q : ℕ) :
    Storage.bits (Assembly.Joint q (Mem p × Register p w)) ≤
      Nat.clog 2 (2*q+2) + (memBits p + (portWidth p + w)) :=
  (Assembly.joint_bits _ _).trans <| Nat.add_le_add_left
    ((product_bits _ _).trans (Nat.add_le_add (mem_bits p) (UniformGate.width p w))) _

theorem total_bits (p : Profile) (u w q : ℕ) :
    Storage.bits ((Fin u → Matrix p) × Assembly.Joint q (Mem p × Register p w)) ≤
      u*(p.n*(p.n*p.d)) + (Nat.clog 2 (2*q+2) + (memBits p + (portWidth p + w))) :=
  (product_bits _ _).trans <| Nat.add_le_add
    ((Storage.encoding _ _).mp ⟨(encodeCache p u).toEmbedding⟩) (register_bits p w q)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Loader
