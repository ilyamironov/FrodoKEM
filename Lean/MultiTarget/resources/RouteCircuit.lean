import RouteSpace
import RouteFormula
import RouteBoard
import RouteSweep
import RouteElementary
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! A shared clean prefix followed by the unchanged compact register.
The data controls of the arithmetic marker are read from the prefix.
Its destination is the old slot flag at its translated physical address. -/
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
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "data₀" => laneData a j z i
local notation "sig" => flag a sz j i
local notation "taps" => wire a sz j i
attribute [local irreducible] placeWidth


def offset (p : Profile) (u : ℕ) := dataBits p u + pool p u

def width := offset p U + D

def pad (x : AddressWire.Space p (D+1)) : AddressWire.Space p (width a sz j+1) :=
  extend K₀ (fun _ : Fin N₀ => false) x

def label (x : board) := pad a sz j (packed₀ x)

theorem label_inj : Function.Injective (label a sz j z) :=
  (extend_inj K₀ (fun _ : Fin N₀ => false)).comp (SelectScan.packed_inj a sz j z)

def pinCode (q : Fin U × Pin p) : List (AddressWire.Instr p (width a sz j+1)) :=
  place p (operandExpr z q) (fun t => boardAt N₀ K₀ (taps t))
    (inputAt K₀ D (source U q)) (workAt N₀ D (operand_fits z q))

def load := (order p U).flatMap (pinCode a sz j z i)

def core : List (AddressWire.Instr p (width a sz j+1)) :=
  place p (formula p U) (fun t => inputAt K₀ D (source U t))
    (boardAt N₀ K₀ sig) (workAt N₀ D (core_fits p U))

/-- The two XOR sweeps are identical. Their inputs exclude the destination
flag, so the second sweep erases the first even after a successful hit. -/
def code := load a sz j z i ++ core a sz j i ++ load a sz j z i

theorem pin_elementary (q : Fin U × Pin p) :
    ∀ g ∈ pinCode a sz j z i q, MarkGate.Elementary g :=
  place_elementary _ _ _ _ _ (fun _ => (distinct _ _ _).symm)
    (fun _ _ => clear_board _ _ _) (fun _ => separate _ _ _) (work_inj _)

omit hu hc in
theorem core_elementary : ∀ g ∈ core a sz j i, MarkGate.Elementary g :=
  place_elementary _ _ _ _ _ (fun _ => distinct _ _ _)
    (fun _ _ => separate _ _ _) (fun _ => clear_board _ _ _) (work_inj _)

theorem elementary : ∀ g ∈ code a sz j z i, MarkGate.Elementary g := by
  have ok : ∀ g ∈ load a sz j z i, MarkGate.Elementary g := by
    intro g hg
    obtain ⟨q,_,mem⟩ := List.mem_flatMap.mp hg
    exact pin_elementary a sz j z i q _ mem
  intro g hg
  simp only [code,List.mem_append] at hg
  rcases hg with ((h|h)|h)
  · exact ok g h
  · exact core_elementary a sz j i g h
  · exact ok g h

theorem no_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (code a sz j z i)).calls = 0 ∧
    (AddressWire.compile coin (code a sz j z i)).queries = 0 :=
  elementary_queries _ (elementary a sz j z i) coin

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
