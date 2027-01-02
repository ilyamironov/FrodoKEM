import CollectLayout
import CollectCopy
import RouteCorrect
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
/-- The control is the private reply, and the target is one row of
the bank. Both are existing wires on the common register. -/
def control (k : Fin B) : Fin (width a sz j+1) := A (src a sz j k)
def target (k : Fin B) : Fin (width a sz j+1) := A (dst a sz j i k)

def code := copy p (control a sz j) (target a sz j i)

def gates (p : Profile) := p.secBytes*8

omit hu hc in
theorem disjoint (k l : Fin B) : control a sz j k ≠ target a sz j i l := by
  intro eq
  have v : N₀+K₀+(src a sz j k).val = N₀+K₀+(dst a sz j i l).val := congrArg Fin.val eq
  exact apart a sz j i k l (Fin.ext (Nat.add_left_cancel v))

omit hu hc in
theorem target_inj : Function.Injective (target a sz j i) := by
  intro k l e
  have h : N₀+K₀+(dst a sz j i k).val = N₀+K₀+(dst a sz j i l).val := congrArg Fin.val e
  exact dst_inj a sz j i (Fin.ext (Nat.add_left_cancel h))

omit hu hc in
theorem cnot_only : ∀ g ∈ code a sz j i, ∃ s t, s ≠ t ∧
    g = AddressWire.Instr.legacy (.localGate (.cx s t)) := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨_,_,disjoint a sz j i k k,rfl⟩

omit hu hc in
theorem elementary : ∀ g ∈ code a sz j i, MarkGate.Elementary g :=
  copy_elementary p (disjoint a sz j i)

omit hu hc in
theorem length : (code a sz j i).length = gates p :=
  copy_length p _ _

omit hu hc in
theorem no_queries {t : ℕ} (c : Coins p t) :
    (AddressWire.run (code a sz j i)).calls = 0 ∧
    (AddressWire.compile c (code a sz j i)).queries = 0 :=
  elementary_queries _ (elementary a sz j i) c

theorem control_read (x : board) (k : Fin B) : (E x).2.2 (control a sz j k) = x.1.2 k := by
  simp only [label,pad,control,read_board]
  exact src_read a sz j z x k

theorem target_read (x : board) (k : Fin B) : (E x).2.2 (target a sz j i k) = x.2.1 i k := by
  simp only [label,pad,target,read_board]
  exact dst_read a sz j z i x k

theorem target_change (x : board) (k : Fin B) :
    (E (SelectScan.collect a j (caps:=caps) i x)).2.2 (target a sz j i k) =
      ((E x).2.2 (target a sz j i k) ^^ (E x).2.2 (control a sz j k)) := by
  rw [target_read,target_read,control_read]
  simp only [SelectScan.collect,Free.toggle,ite_true]
  rfl


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
