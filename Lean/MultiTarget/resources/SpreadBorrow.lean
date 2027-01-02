import FeedBoard
import MonitorOracle
import SelectBank
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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
local notation "X" => PublicGen.ofFamily a sz
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Z" => Register p N × Aux p U × Port p × P
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
local notation "anc" => (fun r : board₀ => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "pack" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

open Compact.Placement
/- The initialized selector alone contains enough prefix wires, including
    the last prefix, even at source time zero. -/
include sz in
omit hu hc in
theorem fits : M+1 ≤ N := by
  unfold Packed.Tick.Sweep.wires Packed.Tick.payloadWidth Pulse.Payload.width
  omega

omit hu hc in
private theorem scratch_field (r : Fin (M+1)) :
    Access (layoutBoard a sz j).put (portWidth p + r.val)
      (fun x => x.1.2 (Fin.castLE (fits a sz j) r)) := by
  unfold layoutBoard
  apply Access.resize
  unfold packBoard
  dsimp only
  exact ((raw_access (Fin.castLE (fits a sz j) r)).second (portCode p)).first _

def scratch (r : Fin (M+1)) : Fin (D+1) :=
  ⟨portWidth p + r.val, Nat.lt_succ_of_lt (scratch_field a sz j r).fits⟩

omit hu hc in
theorem scratch_pos (r : Fin (M+1)) :
    (scratch a sz j r).val = portWidth p + r.val := rfl

theorem scratch_read (x : board₀) (r : Fin (M+1)) :
    (pack x).2.2 (scratch a sz j r) = false := by
  have zero : (run a sz j z).initial.1.2 (Fin.castLE (fits a sz j) r) = false := by
    rw [run_eq]; rfl
  exact (scratch_field a sz j r).get p (run a sz j z).initial (anc x) zero _ rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
