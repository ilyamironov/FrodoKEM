import SynthScanHit
import BitRecordSelect

/-! Projections of the packed wires. Padding and cells containing none are
represented by two distinct tags. The decoder never searches a table of
addresses, byte strings or seeds. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {m a u c : ℕ} {I : Type} [Fintype I]

open Arithmetic
open RowCheck (SlotRow)
open QuantumSparseHadamard (finWord)

def decodeAddress (p : Profile) (xs : Bits (addressWidth p)) : Derive p :=
  let t := (@concat (8*p.secBytes) (8*p.secBytes+8*p.saltBytes)).symm xs
  let u := (@concat (8*p.secBytes) (8*p.saltBytes)).symm t.2
  (unpackBytes _ t.1,unpackBytes _ u.1,unpackBytes _ u.2)

theorem decode_address (p : Profile) (a : Derive p) :
    decodeAddress p (Physical.address p a) = a := by
  change decodeAddress p (concat (bytes _ a.1,concat (bytes _ a.2.1,bytes _ a.2.2))) = a
  simp only [decodeAddress,Equiv.symm_apply_apply,unpack_bytes]

theorem bytes_unpack (n : ℕ) (xs : Bits (8*n)) : bytes n (unpackBytes n xs) = xs := by
  have h : Function.Bijective (bytes n) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨(bytes n).injective,by
      rw [← Fintype.card_congr (SeededEncryption.bytesEquiv n)]
      simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_mul]
      rfl⟩
  obtain ⟨v,rfl⟩ := h.surjective xs
  rw [unpack_bytes]

theorem address_projection (p : Profile) (xs : Bits (addressWidth p)) :
    Physical.address p (decodeAddress p xs) = xs := by
  change concat (bytes _ (decodeAddress p xs).1,concat
    (bytes _ (decodeAddress p xs).2.1,bytes _ (decodeAddress p xs).2.2)) = xs
  simp only [decodeAddress,bytes_unpack,Prod.mk.eta,Equiv.apply_symm_apply]
  exact (@concat (8*p.secBytes) (8*p.secBytes+8*p.saltBytes)).apply_symm_apply xs

def decodeSeed (p : Profile) (xs : Bits (8*p.seedSEBytes)) : Seed p :=
  (SparseDB.seedBits p).symm (finWord _ (QSelected.pack xs).toFin)

theorem decode_seed (p : Profile) (s : Seed p) :
    decodeSeed p (QSelected.wires (SparseDB.code (SparseDB.seedBits p) s)) = s := by
  rw [decodeSeed,QSelected.pack_wires,SparseDB.code,BitVec.toFin_ofFin,
    Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem seed_wires (p : Profile) (xs : Bits (8*p.seedSEBytes)) :
    QSelected.wires (SparseDB.code (SparseDB.seedBits p) (decodeSeed p xs)) = xs := by
  simp only [decodeSeed,SparseDB.code,Equiv.apply_symm_apply,Equiv.symm_apply_apply,BitVec.ofFin_toFin]
  funext i
  rw [QSelected.wires,QSelected.pack,Encoding.bit_bitsLE _ i.isLt,dite_eq_left i.isLt]

def unpackSlot (p : Profile) (x : Slot (addressWidth p) (8*p.seedSEBytes) → Bool) :
    Option (SlotRow p) :=
  if x (.inl ()) then
    some (decodeAddress p (fun i => x (.inr (.inl i))),
      if x (.inr (.inr (.inl ()))) then
        some (decodeSeed p (fun i => x (.inr (.inr (.inr i)))))
      else none)
  else none

variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
  (hc : BitRecord.Select.Aligned cx)

include hc in
theorem unpack_correct (o : Option (SlotRow p)) :
    unpackSlot p (row cx (SparseDB.code (SparseDB.seedBits p)) o) = o := by
  have addr (x : Derive p) :
      decodeAddress p (fun i : Fin (addressWidth p) => (cx.encode x).getLsbD i) = x := by
    rw [funext (hc x),decode_address]
  have seed (y : Seed p) : decodeSeed p (fun i : Fin (8*p.seedSEBytes) =>
      (SparseDB.code (SparseDB.seedBits p) y).getLsbD i) = y := decode_seed p y
  cases o with
  | none => rfl
  | some xs =>
    obtain ⟨x,ys⟩ := xs
    cases ys with
    | none =>
      change some (decodeAddress p (fun i : Fin (addressWidth p) => (cx.encode x).getLsbD i),
        (none : Option (Seed p))) = some (x,none)
      rw [addr]
    | some y =>
      change some (decodeAddress p (fun i : Fin (addressWidth p) => (cx.encode x).getLsbD i),
        some (decodeSeed p (fun i : Fin (8*p.seedSEBytes) =>
          (SparseDB.code (SparseDB.seedBits p) y).getLsbD i))) = some (x,some y)
      rw [addr,seed]

def readBank (p : Profile) (t : TableBits m (addressWidth p) (8*p.seedSEBytes) → Bool) :
    Rows p m := fun k => unpackSlot p (fun j => t (k,j))

include hc in
theorem readBank_packed (r : QuantumSparseStorage.Register (Derive p) (Seed p)) (k : Fin m) :
    readBank p (packed m cx (SparseDB.code (SparseDB.seedBits p)) r) k =
      (r.val.drop k.val).head? := by
  simp only [readBank,SparseDB.slot_input,unpack_correct cx hc]

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan
