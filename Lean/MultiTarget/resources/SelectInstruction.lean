import SelectReversal
import SelectLinear
import SelectBudget
import SelectCostWork

/-! Entry point for the select instruction. The two modes use the same
tag schedule on the same register. Price.charged and invoice bound the
cost in the reversible macro model described in SelectPriceBound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
variable {t : ℕ} (coin : Coins p t)
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "ht" => PrivateCoins.eval coin
local notation "base" => program a sz j z AddressWire.run
local notation "physical" => program a sz j z (AddressWire.seeded coin)
local notation "V" => Assembly.gate h T physical
local notation "R" => Routed.Joint.programs a j (caps j) z ht T
local notation "load" => loaded a sz j z ht T
local notation "actual" => Label p (widths j) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

/-- Pointwise in the coefficients, with no averaging over coins or queries.
Includes coherent superpositions of different adaptive instructions. -/
theorem seeded_agrees (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    V (sumState (load A i) v) =
      Assembly.gate ht T base (sumState (load A i) v) := by
  have hs := seeded_correct a sz j z h T coin
  have hi₀ := ideal_correct a sz j z ht T
  exact (hs.superposition a sz j z ht T A ha i hi v hv).trans
    (hi₀.superposition a sz j z ht T A ha i hi v hv).symm

/-- Recover both programs, with cleanup and the exact logical query counts.
The auxiliary tape h in the seeded evaluator is arbitrary. -/
theorem verified :
    let m := Free.SelectSchedule.printer a sz
    let raw := (m.machine.run j (serial true z) (m.time j)).output
    let n := 2*U+8*Q+7
    raw.length = 3*n ∧
    read a sz j z AddressWire.run raw = some (base,n) ∧
    read a sz j z (AddressWire.seeded coin) raw = some (physical,n) ∧
    Correct a sz j z h T (Assembly.gate h T base) ∧ CleanPair a sz j z h T (Assembly.gate h T base) ∧
    Correct a sz j z ht T V ∧ CleanPair a sz j z ht T V ∧
    (base).calls = 4*U ∧ (physical).calls = 0 ∧
    ((base).lower h).queries = 16*Q+8 ∧ ((physical).lower h).queries = 16*Q+8 := by
  have p₀ := Price.ideal_calls a sz j z h
  have p₁ := Price.seeded_calls a sz j z coin h
  have count : 4*(2*(Q+Q)+2) = 16*Q+8 := by omega
  exact ⟨(Free.SelectSchedule.printed a sz j z).2.1,from_printer a sz j z _,
    from_printer a sz j z _,ideal_correct a sz j z h T,clean_ideal a sz j z h T,
    seeded_correct a sz j z h T coin,clean_seeded a sz j z h T coin,p₀.1,p₁.1,
    p₀.2.1.trans count,p₁.2.1.trans count⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
