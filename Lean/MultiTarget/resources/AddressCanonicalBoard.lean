import AddressCanonical
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

namespace Board
variable (w u c q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (T : Table p) (fit : ops.length ≤ q)
    {t : ℕ} (coin : Coins p t)

/-- No padded history or legal source transcript is required. -/
theorem any_initial (x : Register p (span p w q k)) :
    prepared (physical w u c q k z idx ops T fit coin) (before w u c q k x) =
    prepared (read w u c q k z idx ops (PrivateCoins.eval coin) T fit) (before w u c q k x) := by
  rw [physical,read,full_apply,full_apply]
  exact clean_column _ _ _ _ coin (setup_clean w q k z idx ops _ T x)

/-- Any superposition over the clean board embedding, including states
that have no representation as a legal adaptive source history. -/
theorem any_clean (ψ : State (Register p (width p w u c q k + 1)))
    (clean : ∀ x, ψ x ≠ 0 → ∃ v, before w u c q k v = x) :
    physical w u c q k z idx ops T fit coin ψ =
    read w u c q k z idx ops (PrivateCoins.eval coin) T fit ψ := by
  apply on_supported
  intro x hx
  obtain ⟨v,rfl⟩ := clean x hx
  exact any_initial w u c q k z idx ops T fit coin v

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
