import JoinFrameDecode
import JointRun
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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

namespace Frame
open UniformCircuit.Routine.Streaming
open AddressWire.Binary.Framing (Symbol)
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "D" => placeWidth a sz j
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
local notation "Q" => a.uniform.time j
local notation "U" => users j

attribute [local irreducible] printer
local notation "m₀" => printer a sz
variable (y x bt bs : ℕ)
local notation "b" => resources a sz j y x bt bs
local notation "s" => program a sz j z AddressWire.run

def time (n : ℕ) := clock a sz j + (b).time n
def space (n : ℕ) := memory a sz j + (b).space n

/-- A conservative sum, allowing a retained copy of the whole printed
schedule at every prefix. The execution account still contains its
smaller body print allowance. Local implementation and decoding costs
are supplied in the rates and extra preprocessing budgets. -/
theorem budget (mode : Public.Mode) (i : Fin (Meter.draws mode))
    (c : Coins p ((b).length (Meter.draws mode))) :
    let n := Meter.draws mode
    let mon := (s).compile (Q+Q)
    let sim := (m₀).machine.run j (In j z)
    (m₀).machine.states + (m₀).time j + Wire.monitorTime b mon n i c ≤ time a sz j y x bt bs n ∧
    ∀ k ≤ (m₀).time j, (sim k).space + (output a sz j z).length +
      Wire.monitorSpace b mon n ≤ space a sz j y x bt bs n := by
  dsimp only
  rw [program_eq]
  obtain ⟨runCost,storage⟩ := Join.run_bound a sz j z y x bt bs mode i c
  exact ⟨Nat.add_le_add_left runCost _, fun k hk =>
    Nat.add_le_add ((printed a sz j z).2.2.2 k hk) storage⟩

theorem uniform {Y X BT BS L : ℕ → ℕ}
    (hy : Poly Y) (hx : Poly X) (ht : Poly BT) (hs : Poly BS) (hl : Poly L) :
    Poly (m₀).time ∧
    Poly (fun i => time a sz i (Y i) (X i) (BT i) (BS i) (L i)) ∧
    Poly (fun i => space a sz i (Y i) (X i) (BT i) (BS i) (L i)) := by
  obtain ⟨print,clk,mem⟩ := print_poly a sz
  obtain ⟨speed,store⟩ := Join.run_poly a sz hy hx ht hs hl
  exact ⟨print,clk.add speed,mem.add store⟩

end Frame


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
