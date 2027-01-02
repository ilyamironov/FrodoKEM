import LowOriginal
import LowBudget
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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

open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (missing plan formulaGates fields indexedEmit)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool traversal printer selection

open AddressWire.Print (meter meter_append meter_congr)
open Figure5LimitedEncoding (bits)
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "m₀" => printer a sz
local notation "xs" => selection a sz j z

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "U" => users j
local notation "Q" => a.uniform.time j
local notation "M" => 2*(Q+Q)+2
local notation "ht" => PrivateCoins.eval coin
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)

/-- One binary output implements the logical and seeded versions, with
    live-column and cleanup guarantees and no fee for any typed macro. -/
theorem verified :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (placeWidth a sz j) raw = some xs ∧
    SelectScan.Correct a sz j z h T V₀ ∧ SelectScan.Correct a sz j z ht T V₁ ∧
    SelectScan.CleanPair a sz j z h T V₀ ∧ SelectScan.CleanPair a sz j z ht T V₁ ∧
    (AddressWire.run xs).calls = 4*U ∧ (AddressWire.compile coin xs).queries = 4*M ∧
    (xs).length ≤ gateCap a j ∧ AddressWire.charge t xs ≤ runTime p U Q (widths j) t ∧
    Storage.bits reg ≤ registerCap a sz j ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length + Storage.bits reg +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz j t := by
  obtain ⟨done,out,parsed,time,cap,space⟩ := budget a sz j z t
  obtain ⟨len,cost⟩ := physical a sz j z t
  obtain ⟨calls,queries⟩ := queries a sz j z coin
  exact ⟨done,out,parsed,Original.ideal_correct a sz j z h T,Original.seeded_correct a sz j z T coin,
    Original.clean_ideal a sz j z h T,Original.clean_seeded a sz j z T coin,calls,queries,
    len,cost,lane_qubits p (placeWidth a sz j) 0,time,cap,space⟩

/-- Correctness for instructions recovered by the parser. -/
theorem parsed_correct (ops : List (AddressWire.Instr p (placeWidth a sz j+1)))
    (ok : AddressWire.Binary.parse p (placeWidth a sz j)
      ((m₀).machine.run j (serial true z) ((m₀).time j)).output = some ops) :
    ops = xs ∧
    SelectScan.Correct a sz j z h T (Assembly.gate h T (AddressWire.run ops)) ∧
    SelectScan.Correct a sz j z ht T (Shared.Circuit.run T (AddressWire.compile coin ops)) ∧
    SelectScan.CleanPair a sz j z h T (Assembly.gate h T (AddressWire.run ops)) ∧
    SelectScan.CleanPair a sz j z ht T (Shared.Circuit.run T (AddressWire.compile coin ops)) := by
  have eq := Option.some.inj (ok.symm.trans (budget a sz j z t).2.2.1)
  subst ops
  exact ⟨rfl,Original.ideal_correct a sz j z h T,Original.seeded_correct a sz j z T coin,
    Original.clean_ideal a sz j z h T,Original.clean_seeded a sz j z T coin⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
