import MonitorBoardAction
import MonitorBoardCode
import MonitorBoardLayout
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Detector
open AddressWire.Install (Moves)
open WideRead.Board (outcome before)
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j
local notation "Reg" => Register p (WideRead.span p W Q S)
local notation "target" => AddressWire.Space p (d+1)

variable (idx : Option ℕ) (h : Tape p) (T : Table p)
    (x : Register p (Packed.Tick.Sweep.wires p (widths j) (users j) (caps j)
        (a.uniform.time j) (2*a.uniform.time j)) ×
      Aux p (users j) × Port p × Coherent.Synth.Hardware p (widths j) (users j)
        (a.uniform.time j) (SynthField.need p (widths j))
        (WideRead.Board.reserve p (widths j) (users j) (caps j) (a.uniform.time j)))
    (v : Register p (WideRead.span p (widths j) (a.uniform.time j)
      (BitSparse.Packed.reserveSize p (widths j) (a.uniform.time j)
        (SynthField.need p (widths j)))))
local notation "src" => Wired.embed a sz j z x
local notation "done₀" => outcome W Q S z idx ops h T v
local notation "logical₀" => Assembly.gate h T (AddressWire.run (code a sz j z idx))

def response : target := AddressWire.Install.embed (wires a sz j) (register a sz j z x).2
  (AddressWire.empty p,done₀)

local notation "y₀" => response a sz j z idx h T x v

/-- Even a dirty selector, private port or payload is preserved on the
nose.  The single trailing scratch bit is covered by the same theorem. -/
theorem spectators (i : Fin (d+1)) (hi : ∀ b, wires a sz j b ≠ i) :
    (y₀).2.2 i = (src).2.2 i :=
  AddressWire.Install.outside _ _ _ _ hi

theorem restored : (y₀).1 = AddressWire.empty p ∧ (y₀).2.1 = (initial p 0).1 :=
  ⟨rfl,WideRead.Board.outcome_header W Q S z idx ops h T v⟩

theorem output : (y₀).2.2 (indicator a sz j) = (done₀).2 (Fin.last D) := by
  rw [← signal]
  exact AddressWire.Install.bit _ _ _ _

theorem moves (he : board a j (caps:=caps) x = before W U cap Q S v) :
    Moves logical₀ src y₀ := by
  have hh : (board a j (caps:=caps) x).1 = (initial p 0).1 := by rw [he];rfl
  rw [← entry a sz j z x hh,he]
  exact (WideRead.Board.logical_moves W Q S z idx ops valid h T v).along
    (AddressWire.Install.logical (wires a sz j) (register a sz j z x).2 _ h T)

theorem undo (he : board a j (caps:=caps) x = before W U cap Q S v) :
    Moves (Assembly.gate h T (AddressWire.run (AddressWire.dagger (code a sz j z idx))))
      y₀ src := by
  rw [AddressWire.dagger_run]
  exact (moves a sz j z idx h T x v he).reverse

variable {t : ℕ} (coin : Coins p t)
local notation "actual₀" => Shared.Circuit.run T (AddressWire.compile coin (code a sz j z idx))

theorem actual_moves (he : board a j (caps:=caps) x = before W U cap Q S v) :
    Moves actual₀ src (response a sz j z idx (PrivateCoins.eval coin) T x v) := by
  have hh : (board a j (caps:=caps) x).1 = (initial p 0).1 := by rw [he];rfl
  rw [← entry a sz j z x hh,he]
  exact (WideRead.Board.actual_moves W Q S z idx ops valid T v coin).along
    (AddressWire.Install.actual (wires a sz j) (register a sz j z x).2 _ coin T)

theorem actual_undo (he : board a j (caps:=caps) x = before W U cap Q S v) :
    Moves ((AddressWire.compile coin (AddressWire.dagger (code a sz j z idx))).run T)
      (response a sz j z idx (PrivateCoins.eval coin) T x v) src := by
  rw [AddressWire.compile_adjoint]
  exact (actual_moves a sz j z idx T x v coin he).reverse

/-- Logical and seeded evaluation agree on arbitrary superpositions of
clean board inputs. Spectators may depend on the source label. -/
theorem agree (ψ : State target) (clean : ∀ i, ψ i ≠ 0 →
    ∃ x : Z, ∃ v : Reg, Wired.embed a sz j z x = i ∧
      board a j (caps:=caps) x = before W U cap Q S v) :
    actual₀ ψ = Assembly.gate (PrivateCoins.eval coin) T (AddressWire.run (code a sz j z idx)) ψ := by
  apply WideRead.on_supported
  intro i hi
  obtain ⟨x,v,rfl,he⟩ := clean i hi
  exact (actual_moves a sz j z idx T x v coin he).column.trans
    (moves a sz j z idx (PrivateCoins.eval coin) T x v he).column.symm

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
