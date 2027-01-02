import CollectFetchCost
import CollectPassPrint
import CollectReserve
import CollectInvoice
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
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

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => p.secBytes*8
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth

open private MarkPrint.checked_of from MarkPrintBound
open Figure5LimitedEncoding (bits)
local notation "m₀" => passPrinter a sz
local notation "xs" => pass a sz j z
local notation "R₀" => passClock a sz j
attribute [local irreducible] AddressWire.Bridge.exchange pool

/-- One complete print, one coefficient and basis setup, one flat execution. -/
def totalTime (t : ℕ) :=
  R₀ + Shadow.setup p t + (passTime a j t + 1)

/-- Retain the whole printed output, circuit register, coefficients,
    multiplication tensor and Horner workspace simultaneously. -/
def totalSpace (t : ℕ) :=
  MarkPrint.memory j (packetLength p sz j) R₀ + passBits a sz j +
    registerCap a sz j + reserve p t

theorem pass_uniform {f : ℕ → ℕ} (hf : Poly f) :
    Poly (passPrinter a sz).time ∧ Poly (passClock a sz) ∧ Poly (passBits a sz) ∧
    Poly (fun j => totalTime a sz j (f j)) ∧ Poly (fun j => totalSpace a sz j (f j)) ∧
    Poly (fun j => 2*totalTime a sz j (f j)) := by
  obtain ⟨_,elapsed,bin⟩ := pass_poly a sz hf
  obtain ⟨room,setup⟩ := reserve_poly p hf
  have clk := passClock_poly a sz
  have reg := (dimensions a sz).2.1
  have time := (clk.add setup).add (elapsed.add (Poly.const 1))
  exact ⟨(passPrinter a sz).polynomial,clk,bin,time,
    (((memory_poly sz p clk).add bin).add reg).add room,(Poly.const 2).mul time⟩

/-- One pass loads and a second unloads. A standalone selection can
    budget four private calls per user, with the same tape on each pass. -/
theorem selection_poly :
    Poly (fun j => 2*totalTime a sz j (4*users j)) ∧
    Poly (fun j => totalSpace a sz j (4*users j)) := by
  obtain ⟨_,_,_,_,sp,tm⟩ := pass_uniform a sz ((Poly.const 4).mul sz.polynomial.1)
  exact ⟨tm,sp⟩

theorem pass_budget (t : ℕ) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p (width a sz j) raw = some xs ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz j t ∧
    raw.length ≤ passBits a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length +
      Storage.bits (AddressWire.Space p (width a sz j+1)) +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤ totalSpace a sz j t := by
  obtain ⟨_,cost,bin⟩ := pass_cost a sz j z t
  obtain ⟨_,done,parsed,len,mem⟩ := MarkPrint.checked_of p m₀ j z _ _ xs rfl
    (passClock_bound a sz j) bin
  have l := (le_min_iff.mp len).2
  refine ⟨done,((m₀).generates j z).2,parsed,
    Nat.add_le_add (Nat.add_le_add_right (passClock_bound a sz j) _)
      (Nat.add_le_add_right cost 1),l,?_⟩
  intro k hk
  have bound := mem k hk
  change _ ≤ MarkPrint.memory j (serial true z).length _ at bound
  rw [MatrixOracle.serial_exact] at bound
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add bound l) (lane_qubits p (width a sz j) 0)) (reserve_le p t)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
