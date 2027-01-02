import StructQuery
import UniformTranslate

/-! The measured lane writes seed octets first, then prekey octets.
The private port uses a field-valued output. Identify its binary
encoding with the low-bit-first wire convention. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Frodo.KEM (Profile)
open PrivateCoins Rewind Assembly QuantumChallengeCell
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a q : ℕ}

open private Figure5LimitedEncoding.outputBytes Figure5LimitedEncoding.byte
  from SecurityProofs.Quantum.Figure5.LimitedEncoding

private theorem bit_at (xs : List UInt8) (i : ℕ) (hi : i < xs.length) (j : Fin 8) :
    (Figure5Wire.bits xs)[j.val + 8*i]? = some ((xs[i]).toBitVec.getLsbD j) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    change ((Figure5Wire.octetBits x ++ Figure5Wire.bits xs)[j.val + 8*i]?) = _
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by simp [Figure5Wire.octetBits])]
      simp only [Nat.mul_zero, Nat.add_zero, Figure5Wire.octetBits,List.getElem?_ofFn,
        dite_eq_left j.isLt, List.getElem_cons_zero]
    | succ i =>
      rw [List.getElem?_append_right (by simp [Figure5Wire.octetBits]; omega)]
      rw [show j.val + 8*(i+1) - (Figure5Wire.octetBits x).length = j.val + 8*i by
        simp only [Figure5Wire.octetBits,List.length_ofFn]; omega]
      exact ih i (by simpa using hi)

private theorem bit_octet (b : UInt8) (j : Fin 8) :
    Figure5LimitedEncoding.bit.symm (Figure5LimitedEncoding.byte.symm b.toFin j) =
      b.toBitVec.getLsbD j := by
  change finTwoEquiv ((ZMod.finEquiv 2).symm
    ((ZMod.finEquiv 2) ((@finFunctionFinEquiv 2 8).symm b.toFin j))) = _
  rw [RingEquiv.symm_apply_apply]
  change (((@finFunctionFinEquiv 2 8).symm b.toFin j) == 1) = Nat.testBit b.toNat j
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,Fin.ext_iff]
  rfl

theorem private_bits (x : Field p) (i : Fin (p.secBytes*8)) :
    privateCode p x i = (Figure5Wire.field x)[i.val]?.getD false := by
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m:=p.secBytes) (n:=8)).surjective i
  change Figure5LimitedEncoding.bit.symm
    (Figure5LimitedEncoding.byte.symm ((SeededEncryption.bytesEquiv p.secBytes).symm x
      (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2) =
    (Figure5Wire.bits (Ietf.octets x))[k.val + 8*j.val]?.getD false
  rw [Equiv.symm_apply_apply,bit_at _ _ (by simp [Ietf.octets])]
  exact bit_octet (x[j.val]) k

def coding (p : Profile) : Seed p ≃ Word (8*p.seedSEBytes) :=
  let bij : Function.Bijective (bytes p.seedSEBytes) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨(bytes _).injective,by
      rw [Fintype.card_congr (SparseDB.seedBits p),← Fintype.card_congr (finWord _)]
      simp [Bits]⟩
  let eq : Function.Bijective (@Cell.digits (8*p.seedSEBytes)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨Cell.digits_inj _,by
      rw [← Fintype.card_congr (finWord _)]
      simp [Bits]⟩
  (Equiv.ofBijective _ bij).trans (Equiv.ofBijective _ eq).symm

@[simp] theorem seed_bits (s : Seed p) : Cell.digits (coding p s) = bytes _ s := by
  unfold coding
  dsimp only [Equiv.trans_apply]
  exact Equiv.apply_symm_apply (Equiv.ofBijective _ _) _

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
