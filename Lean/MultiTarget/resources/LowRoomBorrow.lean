import RouteBoard
import LowRoom
import FeedBoard
import MonitorOracle
import SelectBank
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

/-! All selector wires have a fixed address and start at zero on every live packed column. -/
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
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
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
local notation "anc" => (fun r : board₀ => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "pack" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

open Compact.Placement Mark.Route
omit hu hc in
private theorem scratch_field (r : Fin N) :
    Access (layoutBoard a sz j).put (portWidth p + r.val)
      (fun x => x.1.2 r) := by
  unfold layoutBoard
  apply Access.resize
  unfold packBoard
  dsimp only
  exact ((raw_access r).second (portCode p)).first _

def scratch (r : Fin N) : Fin (D+1) :=
  ⟨portWidth p + r.val, Nat.lt_succ_of_lt (scratch_field a sz j r).fits⟩

omit hu hc in
theorem scratch_pos (r : Fin N) :
    (scratch a sz j r).val = portWidth p + r.val := rfl

omit hu hc in
theorem scratch_injective : Function.Injective (scratch a sz j) := by
  intro i k h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : portWidth p + i.val = portWidth p + k.val))

omit hu hc in
theorem scratch_ne_flag (r : Fin N) (i : Fin M) :
    scratch a sz j r ≠ Route.flag a sz j i := by
  apply ne_of_lt
  change portWidth p + r.val < flagPos p U N i.val
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (portWidth p))
  simp only [flagPos,scanStart]
  omega

omit hu hc in
theorem scratch_ne_wire (r : Fin N) (i : Fin M) (t : Tap p U) :
    scratch a sz j r ≠ Route.wire a sz j i t := by
  apply ne_of_lt
  change portWidth p + r.val < Route.pos p W U Q N i.val t
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (portWidth p))
  cases t <;> simp only [Route.pos,bankPos,replyPos,scanStart,opPos,latchPos,
    userPos,slotPos,payloadStart,detectorStart] <;> omega

theorem scratch_read (x : board₀) (r : Fin N) :
    (pack x).2.2 (scratch a sz j r) = false := by
  have zero : (run a sz j z).initial.1.2 r = false := by
    rw [run_eq]; rfl
  exact (scratch_field a sz j r).get p (run a sz j z).initial (anc x) zero _ rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
