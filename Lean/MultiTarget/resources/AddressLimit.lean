import AddressLimitShared
import AddressLimitNames
import PublicLower
import BitLegacy

/-! Physical code lower bounds for the literal header alphabet.
These apply to implementations correct on the whole embedded space. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressLimit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins RewindAmplify Assembly
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

variable {I R : Type} [Fintype I] [Fintype R] {b : ℕ}
    (e : I → Register p (w+1)) (inj : Function.Injective e)
    (clean : ∀ i, addr (e i).1 = blank p) (i₀ : I)
    (f : Program p I → List (Op p (w+1)))

include inj clean i₀ in
theorem private_ready (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b)
    (enc : Field p ↪ QROM.Word b) (ok : Free.Lower.Ready e f (.lookup view enc)) :
    Fintype.card (Figure5QuantumCPA.Addr p) ≤ 1 + (f (.lookup view enc)).length :=
  (private_swaps e inj clean i₀ (f (.lookup view enc)) view enc ok).trans
    (Nat.add_le_add_left (swaps_le _) 1)

include inj clean i₀ in
theorem shared_ready (view : I ≃ QROM.Basis (Shared.Address p) R b)
    (enc : Shared.Answer p ↪ QROM.Word b) (ok : Free.Lower.Ready e f (.block (.lookup view enc))) :
    Fintype.card (Shared.Address p) ≤ 1 + (f (.block (.lookup view enc))).length :=
  (shared_swaps e inj clean i₀ (f (.block (.lookup view enc))) view enc ok).trans
    (Nat.add_le_add_left (swaps_le _) 1)

include inj clean i₀ in
theorem private_bits (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b)
    (enc : Field p ↪ QROM.Word b) (ok : Free.Lower.Ready e f (.lookup view enc)) :
    MatrixOracle.BitContract.privateCount p ≤ 1 + swaps (f (.lookup view enc)) := by
  rw [← MatrixOracle.BitContract.private_count]
  exact private_swaps e inj clean i₀ _ view enc ok

include inj clean i₀ in
theorem shared_bits (view : I ≃ QROM.Basis (Shared.Address p) R b)
    (enc : Shared.Answer p ↪ QROM.Word b) (ok : Free.Lower.Ready e f (.block (.lookup view enc))) :
    2^(8*p.seedSEBytes+1) ≤ 1 + swaps (f (.block (.lookup view enc))) := by
  rw [← MatrixOracle.BitContract.shared_count]
  exact shared_swaps e inj clean i₀ _ view enc ok


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit
