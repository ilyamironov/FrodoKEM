import RoutePinsBits
import RoutePackedSeed
import SynthScanSlot

/-! The sparse row stores octets in the opposite order from the public
expansion address. The reversal is a static choice of source wires.
Both slot tags must be set for the seed payload to contribute. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Arithmetic
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500

private theorem index_parts {n : ℕ} (k : Fin (8*n)) :
    ∃ (a : Fin n) (b : Fin 8), byteIndex a b = k := by
  obtain ⟨⟨a,b⟩,rfl⟩ := ((finProdFinEquiv (m:=n) (n:=8)).trans
    (finCongr (Nat.mul_comm _ _))).surjective k
  exact ⟨a,b,rfl⟩

theorem bytes_zero (n : ℕ) (k : Fin (8*n)) :
    bytes n (Vector.replicate n 0) k = false := by
  obtain ⟨a,b,rfl⟩ := index_parts k
  rw [byteIndex_eval]
  simp [Vector.get]

theorem shift_bits (p : Profile) (s old : Seed p) (k : Fin (8*p.seedSEBytes)) :
    bytes _ (SynthScan.shiftSeed s old) k = (bytes _ old k ^^ bytes _ s k) := by
  obtain ⟨a,b,rfl⟩ := index_parts k
  rw [byteIndex_eval,byteIndex_eval,byteIndex_eval]
  simp [SynthScan.shiftSeed,QSelected.fetchBytes,Vector.get,QSelected.fetchWord_eq]
  rfl

theorem decode_bits (p : Profile) (xs : Bits (8*p.seedSEBytes)) (k : Fin (8*p.seedSEBytes)) :
    bytes _ (SynthScan.decodeSeed p xs) k = xs (BitSparse.Packed.reverseBytes _ k) := by
  have h := BitSparse.Packed.seedOrder (p:=p) (SynthScan.decodeSeed p xs) k
  rw [StructPort.Route.code_bit,StructPort.Measured.seed_bits] at h
  exact h.symm.trans (congrFun (SynthScan.seed_wires p xs) _)

theorem seed_bits (p : Profile) (slot : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes) → Bool)
    (k : Fin (8*p.seedSEBytes)) :
    bytes _ (RowCheck.unpack p (SynthScan.unpackSlot p slot)).2.2 k =
      ((slot (.inl ()) && slot (.inr (.inr (.inl ())))) &&
        slot (.inr (.inr (.inr (BitSparse.Packed.reverseBytes _ k))))) := by
  cases h : slot (.inl ()) <;> cases hs : slot (.inr (.inr (.inl ()))) <;>
    simp only [SynthScan.unpackSlot,h,hs,Bool.false_eq_true,ite_true,ite_false,RowCheck.unpack,
      decode_bits,bytes_zero,Bool.true_and,Bool.false_and]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
