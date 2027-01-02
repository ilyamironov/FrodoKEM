import AddressDetector
import AddressCanonicalBoard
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

local notation "N" => width p w u c q k
local notation "printed" => AddressWire.Binary.encode (wired w q k z idx ops fit)
local notation "det" => AddressWire.compile coin (fromBits p N printed)

/-- The whole decoded circuit agrees with the logical reader on arbitrary
superpositions over the initial board, for every finite coefficient
vector, including ones whose action differs on invalid addresses. -/
theorem wired_clean (ψ : State (Register p (N+1))) (φ : State (AddressWire.Space p (N+1)))
    (clean : ∀ x, ψ x ≠ 0 → ∃ v, before w u c q k v = x)
    (eq : ∀ x, φ (AddressWire.empty p,x) = ψ x) (x : Register p (N+1)) :
    (det).run T φ (AddressWire.empty p,x) =
      read w u c q k z idx ops (PrivateCoins.eval coin) T fit ψ x := by
  rw [← any_clean w u c q k z idx ops T fit coin ψ clean]
  exact wired_along w q k z idx ops fit coin T ψ φ eq x

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
