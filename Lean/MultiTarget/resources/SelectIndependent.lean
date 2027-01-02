import SelectProgram
import MonitorShared

/-! The fixed-coin select program contains no private lookup instruction,
including on the return path. Changing the tape supplied at execution
therefore preserves the entire lowered circuit on the common register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 230000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
open private AddressWire.unused from MonitorShared

variable {p : Profile} {t : ℕ} {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) (j : ℕ) [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
    (z : Packet p (users j) (caps j)) (coin : Coins p t)
local notation "Q" => a.uniform.time j
local notation "M" => 2*(Q+Q)+2
local notation "mode" => AddressWire.seeded coin
local notation "physical" => program a sz j z mode

theorem seeded_no_private : (physical).calls = 0 := by
  have bank (is : List (Fin (users j))) : (fetchAll a sz j z mode is).calls = 0 := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change 0 + (fetchAll a sz j z mode is).calls = 0
      rw [ih]
  have scan (is : List (Fin M)) : (rows a sz j z mode is).calls = 0 := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change (rows a sz j z mode is).calls + 0 = 0
      rw [ih]
  have go : (prepare a sz j z mode).calls = 0 := by
    change (fetchAll a sz j z mode (List.finRange (users j))).calls +
      ((rows a sz j z mode (List.finRange M)).calls + 0) = 0
    rw [bank,scan]
  change (prepare a sz j z mode).calls + (0 + (prepare a sz j z mode).calls) = 0
  rw [go]

theorem seeded_lower (h : Tape p) :
    (physical).lower h = (physical).lower (PrivateCoins.eval coin) :=
  AddressWire.unused _ _ _ (seeded_no_private a sz j z coin)

theorem seeded_gate (h : Tape p) (T : Table p) :
    Assembly.gate h T physical = Assembly.gate (PrivateCoins.eval coin) T physical :=
  congrArg (fun c => Shared.Circuit.run T c) (seeded_lower a sz j z coin h)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
