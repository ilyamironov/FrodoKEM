import PresentLayout
import PresentZero
import FeedCorrect
import MarkPinCount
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
local notation "board" => Port p × Bank p U × P
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth

open Figure5LimitedEncoding (bits)

/-- One user's operand area already fits the zero-test ladder. -/
theorem room (p : Profile) (u : ℕ) [NeZero u] : bits p + 1 ≤ dataBits p u := by
  rw [dataBits, pin_count]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (NeZero.pos u))
  obtain ⟨l, v, g⟩ := p
  cases l <;> cases v <;> cases g <;> decide

def addr (k : Fin (bits p)) : Fin (width a sz j+1) :=
  A (pin a sz j k)

def tmp (r : Fin (bits p+1)) : Fin (width a sz j+1) :=
  inputAt K₀ D (Fin.castLE (room p U) r)

def enable : Fin (width a sz j+1) :=
  workAt N₀ D (Feed.room p U) (0 : Fin 2)

omit hc in
theorem good : Good (addr a sz j) (tmp a sz j) (enable a sz j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r s e
    have h := congrArg Fin.val e
    exact Fin.ext h
  · intro k r
    exact distinct K₀ (Fin.castLE (room p U) r) (pin a sz j k)
  · intro k
    exact (clear_board (n:=N₀) (Feed.room p U) (pin a sz j k) 0).symm
  · intro r
    exact (separate (w:=D) (Feed.room p U) (Fin.castLE (room p U) r) 0).symm

omit hu hc in
theorem addr_inj : Function.Injective (addr a sz j) := by
  intro k l e
  have h : N₀+K₀+(pin a sz j k).val = N₀+K₀+(pin a sz j l).val := congrArg Fin.val e
  exact pin_inj a sz j (Fin.ext (Nat.add_left_cancel h))

theorem clean (x : board) (r : Fin (bits p+1)) :
    (E x).2.2 (tmp a sz j r) = false := by
  simp only [label,pad,tmp,read_input]

theorem disabled (x : board) :
    (E x).2.2 (enable a sz j) = false := by
  simp only [label,pad,enable,read_work]

theorem read_addr (x : board) (k : Fin (bits p)) :
    (E x).2.2 (addr a sz j k) =
      (privateAddr p x.1.1 k ^^ privateAddr p (clear p).1 k) := by
  simp only [label,pad,addr,read_board]
  exact pin_read a sz j z x k

/-- On the entire padded register only the private address may change. -/
theorem untouched (i : Fin U) (x : board) (r : Fin (width a sz j+1))
    (far : ∀ k, r ≠ addr a sz j k) :
    (E (SelectScan.present a j z i x)).2.2 r = (E x).2.2 r := by
  revert far
  refine Fin.addCases (m:=N₀+K₀) (n:=D+1) ?_ ?_ r
  · intro t _
    simp only [label,pad,extend,Physical.Suffix.low]
  · intro t ht
    change (E (SelectScan.present a j z i x)).2.2 (A t) = (E x).2.2 (A t)
    simp only [label,pad,read_board]
    exact outside a sz j z i x t (fun k h => ht k (congrArg A h))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
