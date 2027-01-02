import RouteBoardFields
import RouteBoardPayload
import RouteBoardSlot
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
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

omit hu hc in
theorem pos_lt (i : Fin M) (t : Tap p U) : pos p W U Q N i.val t < D+1 := by
  cases t with
  | bank v b => exact Nat.lt_succ_of_lt (bank_field a sz j v b).fits
  | reply b => exact Nat.lt_succ_of_lt (reply_field a sz j b).fits
  | op b => exact op_lt a sz j b
  | user v => exact user_lt a sz j v
  | latch b => exact latch_lt a sz j b
  | slot b => exact slot_lt a sz j i b

def wire (i : Fin M) (t : Tap p U) : Fin (D+1) := ⟨pos p W U Q N i.val t, pos_lt a sz j i t⟩

theorem wire_value (i : Fin M) (x : board₀) (t : Tap p U) :
    (pack x).2.2 (wire a sz j i t) = values a j (caps:=caps) i x t := by
  cases t with
  | bank v b => exact bank_value a sz j z x v b _ rfl
  | reply b => exact reply_value a sz j z x b _ rfl
  | op b => exact op_value a sz j z i x b _ rfl
  | user v => exact user_value a sz j z i x v _ rfl
  | latch b => exact latch_value a sz j z i x b _ rfl
  | slot b => exact slot_value a sz j z i x b _ rfl

private theorem separated (p : Profile) (w u q n : ℕ) (i : Fin (2*(q+q)+2)) (t : Tap p u) :
    pos p w u q n i.val t ≠ flagPos p u n i.val := by
  have hp : flagPos p u n i.val < payloadStart p u q n := by
    simp only [flagPos,scanStart,payloadStart]
    rw [Nat.mul_comm p.secBytes 8]
    omega
  cases t with
  | bank v b =>
    have h := (bank_access p u v b).fits
    simp only [pos,bankPos,flagPos,scanStart]
    omega
  | reply b => simp only [pos,replyPos,flagPos]; omega
  | op b => simp only [pos,opPos]; omega
  | user v => simp only [pos,userPos]; omega
  | latch b => simp only [pos,latchPos,userPos]; omega
  | slot b =>
    have hd : payloadStart p u q n ≤ detectorStart p w u q n := by
      simp only [payloadStart,detectorStart]
      omega
    simp only [pos,slotPos]
    omega

omit hu hc in
theorem wire_ne_flag (i : Fin M) (t : Tap p U) : wire a sz j i t ≠ flag a sz j i :=
  fun e => separated p W U Q N i t (congrArg Fin.val e)

open Compact.Placement

private theorem protected_bits (i : Fin M) (x : board₀) :
    Except (layoutBoard a sz j).put (flagPos p U N i.val)
      (anc (step a j z i x)) (anc x) := by
  rw [flagPos,start_assoc]
  unfold layoutBoard
  apply Except.resize
  unfold packBoard
  dsimp only
  iterate 3 refine Except.left _ rfl ?_
  refine Except.first ?_ _ rfl
  refine Except.second ?_ _ rfl
  intro k hk
  change SynthScan.flip i _ _ k = _
  have ne : k ≠ i := fun e => hk (congrArg Fin.val e)
  simp [SynthScan.flip,QROM.wordXor,ne,Placement.raw]

/-- In the original compact register the typed action changes only the slot flag.
    All other coordinates, including the header, buses and terminal bit, agree. -/
theorem packed_step (i : Fin M) (x : board₀) :
    pack (step a j z i x) = ((pack x).1,(pack x).2.1,Physical.HeaderGate.put (pack x).2.2
      (flag a sz j i) (SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  by_cases e : k = flag a sz j i
  · subst k
    change (pack (step a j z i x)).2.2 (flag a sz j i) = Physical.HeaderGate.put _ _ _ _
    rw [flag_value,put_here,flag_value]
    simp only [step,SynthScan.mark,SynthScan.flip,QROM.wordXor,ite_true]
  · change (pack (step a j z i x)).2.2 k = Physical.HeaderGate.put _ _ _ k
    rw [other _ _ e]
    exact (protected_bits a sz j z i x).placed p (run a sz j z).initial k
      (fun h => e (Fin.ext h))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
