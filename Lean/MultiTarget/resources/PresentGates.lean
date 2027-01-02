import PresentMask
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable (p : Profile) {n m : ℕ} (a : Fin m → Fin (n+1))
    (t : Fin (m+1) → Fin (n+1)) (f : Fin (n+1)) (d : Bits m)

def flank := zeroCode p a t f ++ mask p false a f d ++ zeroCode p a t f

/-- Conjugate a flag-controlled translation by the endpoint detector. -/
def exchange := flank p a t f d ++ mask p true a f d ++ flank p a t f d

theorem exchange_elementary (ok : Good a t f) :
    ∀ g ∈ exchange p a t f d, MarkGate.Elementary g := by
  have z := zero_elementary p ok
  have b (c : Bool) := mask_elementary p c ok.off d
  simp only [exchange,flank,List.mem_append]
  grind

def weight {m : ℕ} (δ : Bits m) := ((List.finRange m).filter δ).length

theorem exchange_length : (exchange p a t f d).length = 24*m+12+3*weight d := by
  simp only [exchange,flank,List.length_append,zero_length,mask,List.length_map,weight]
  omega

theorem weight_le : weight d ≤ m := by
  simpa only [List.length_finRange,weight] using List.length_filter_le d (List.finRange m)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
