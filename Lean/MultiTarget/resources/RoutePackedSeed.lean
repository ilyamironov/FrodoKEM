import BitSparseReadCost
import BitRecordSelect

/-! The main frame numbers packed seed bytes most significant octet first.
The measured reader sees them in wire order. Reverse the octet indices
at placement time, keeping low-bit-first numbering within each octet. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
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
variable {p : Profile} {w q k d H a b : ℕ}

open private Measured.bit_at from RouteReadBits

private def number (v : Word b) := ((finWord b).symm v).val

private theorem cast_number (e : a = b) (v : Word a) :
    number (Equiv.cast (congrArg Word e) v) = number v := by subst b; rfl

private theorem pair_number (h : Bool) (v : Word b) :
    number (b:=b+1) (h,v) = number v + 2^b * (finTwoEquiv.symm h).val := by
  unfold number; rw [finWord]; rfl

private theorem joined (u : Word a) (v : Word b) :
    number (appendWord a b (u,v)) = number v + 2^b*number u := by
  induction a with
  | zero =>
    have h : number u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((finWord 0).symm u).isLt)
    rw [appendWord,h,Nat.mul_zero,Nat.add_zero]
    exact cast_number (Nat.zero_add b).symm v
  | succ a ih =>
    rcases u with ⟨x,u⟩
    rw [appendWord]
    refine (cast_number (Nat.succ_add a b).symm (x,appendWord a b (u,v))).trans ?_
    rw [pair_number,pair_number,ih,pow_add]
    ring

private theorem atByte (v : Fin b → Fin 256) (i : Fin b) (j : Fin 8) :
    (number (bytesBits b v)).testBit (j.val + 8*i.rev.val) = (v i).val.testBit j := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [bytesBits,Equiv.trans_apply,cast_number (by omega : 8+8*b=8*(b+1))]
    change (number (appendWord 8 (8*b)
      (finWord 8 (v 0),bytesBits b (Fin.tail v)))).testBit _ = _
    rw [joined,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (show number (bytesBits b (Fin.tail v)) < 2^(8*b) from ((finWord (8*b)).symm
      (bytesBits b (Fin.tail v))).isLt)]
    refine Fin.cases ?_ ?_ i
    · rw [ite_eq_right (by simp [Fin.rev]),show j.val + 8*(0 : Fin (b+1)).rev.val - 8*b = j.val
        by simp [Fin.rev]]
      simp [number]
    · intro i
      have hi : i.succ.rev.val = i.rev.val := by simp [Fin.rev]
      rw [hi,ite_eq_left (by omega)]
      exact ih _ i

def reverseBytes (n : ℕ) : Equiv.Perm (Fin (8*n)) :=
  ((finCongr (Nat.mul_comm 8 n)).trans finProdFinEquiv.symm).trans
    ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 8))))

theorem seedOrder (s : Seed p) (i : Fin (8*p.seedSEBytes)) :
    (SparseDB.code (SparseDB.seedBits p) s).getLsbD (reverseBytes _ i) =
      (Route.code (Measured.coding p) s).getLsbD i := by
  rw [Route.code_bit,Measured.seed_bits,SparseDB.code,BitVec.getLsbD_ofFin]
  obtain ⟨⟨u,j⟩,rfl⟩ := ((finProdFinEquiv (m:=p.seedSEBytes) (n:=8)).trans
    (finCongr (Nat.mul_comm _ _))).surjective i
  let v := (SeededEncryption.bytesEquiv _).symm s
  have rev : (reverseBytes _ ((finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))) (u,j))).val =
      j.val + 8*u.rev.val := by
    simp [reverseBytes,finProdFinEquiv_apply_val]
  rw [rev]
  refine (atByte v u j).trans ?_
  have b := Measured.bit_at (Ietf.octets s) u.val (by simp [Ietf.octets]) j
  have hi : j.val+8*u.val < (Figure5Wire.field s).length := by simp; omega
  change _ = (Figure5Wire.field s)[j.val+8*u.val]'hi
  change (Figure5Wire.field s)[j.val+8*u.val]? = some _ at b
  rw [List.getElem?_eq_getElem hi] at b
  exact (Option.some.inj b).symm

def tableOrder (p : Profile) (q a : ℕ) : Equiv.Perm (TableWire p a q) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (reverseBytes _))))

theorem table_bits [LinearOrder (Derive p)] (cx : Address (Derive p) a)
    (r : DB (Derive p) (Seed p)) (i : TableWire p a q) :
    rowBank cx q r (tableOrder p q a i) =
    packed (q+2) cx (Route.code (Measured.coding p)) (QuantumSparseStorage.encode r) i := by
  rcases i with ⟨n,_|(_|(_|j))⟩
  · rfl
  · rfl
  · simp [rowBank,packed,row,tableOrder,value]
  simp only [rowBank,packed,row,tableOrder,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    Equiv.sumCongr_apply,Sum.map_inr]
  cases (QuantumSparseStorage.encode r).val[n.val]? with
  | none => rfl
  | some x =>
    rw [Option.elim_some,Option.elim_some]
    cases x.2 with
    | none => rfl
    | some s => exact seedOrder s j

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
