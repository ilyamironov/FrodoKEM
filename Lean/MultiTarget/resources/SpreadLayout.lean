import FeedBoard
import RouteBoardFields
import SelectPin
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
open private SelectPin.result_bits from SelectPin

local notation "index₀" => Fin (1+addressWidth p)
local notation "start₀" => flagPos p U N M

private theorem base_eq (p : Profile) (u n m k : ℕ) :
    flagPos p u n m + k =
      let h := Figure5LimitedEncoding.bits p + p.secBytes*8
      (portWidth p+n)+((u*(p.secBytes*8)+(h+h))+
        (h+((keyBits p+rowBits p + m)+k))) := by
  simp only [flagPos,scanStart,Nat.add_assoc]

omit hu hc in
private theorem answer_field (k : index₀) :
    Access (layoutBoard a sz j).put (start₀+k.val)
      (fun x => addr (addressWidth p) x.2.2.2.2.1 k) := by
  rw [base_eq]
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let rest := tail.left (Placement.pins p W U Q)
  have ans : Access (addr (addressWidth p)) k.val (fun x => addr (addressWidth p) x k) := by
    exact ⟨k.isLt,fun x r h => congrArg (addr (addressWidth p) x) (Fin.ext h)⟩
  let t := (ans.first rest.put).second (Placement.scan p M)
  exact ((t.second (port p)).second (aux p U)).second (UniformGate.binary p N)

/-- The answer follows all hit bits, tag first, then address bits. -/
def dest (k : index₀) : Fin (D+1) :=
  ⟨start₀+k.val,Nat.lt_succ_of_lt (answer_field a sz j k).fits⟩

omit hu hc in
theorem dest_pos (k : index₀) : (dest a sz j k).val = start₀ + k.val := rfl

omit hu hc in
theorem dest_inj : Function.Injective (dest a sz j) := by
  intro k l h
  have val := congrArg Fin.val h
  rw [dest_pos,dest_pos] at val
  exact Fin.ext (Nat.add_left_cancel val)

theorem dest_read (x : board₀) (k : index₀) :
    (pack x).2.2 (dest a sz j k) = BitRecord.Select.resultBits x.2.2.2.1 k := by
  have zero : addr (addressWidth p) (run a sz j z).initial.2.2.2.2.1 k = false := by
    rw [run_eq]
    rfl
  exact ((answer_field a sz j k).get p (run a sz j z).initial (anc x) zero _ rfl).trans
    (SelectPin.result_bits _ k)

omit hu hc in
private theorem protected_bits (x y : board₀) (e₁ : y.1 = x.1) (e₂ : y.2.1 = x.2.1)
    (e₃ : y.2.2.1 = x.2.2.1) (e₄ : y.2.2.2.2 = x.2.2.2.2) :
    Feed.Frame (layoutBoard a sz j).put (fun k : index₀ => start₀+k.val) (anc y) (anc x) := by
  unfold layoutBoard
  apply Feed.Frame.resize
  unfold packBoard
  simp only [base_eq]
  refine Feed.Frame.left _ rfl ?_
  refine Feed.Frame.left _ (Prod.ext e₂ rfl) ?_
  refine Feed.Frame.left _ e₁ ?_
  refine Feed.Frame.left _ e₃ ?_
  refine Feed.Frame.first ?_ _ e₄
  intro k hk
  exact (hk k rfl).elim

/-- The answer is the only field that may change, including on inputs
    with arbitrary private port, flags and sparse table. -/
theorem outside (x y : board₀) (e₁ : y.1 = x.1) (e₂ : y.2.1 = x.2.1)
    (e₃ : y.2.2.1 = x.2.2.1) (e₄ : y.2.2.2.2 = x.2.2.2.2)
    (r : Fin (D+1)) (far : ∀ k, r ≠ dest a sz j k) :
    (pack y).2.2 r = (pack x).2.2 r :=
  (protected_bits a sz j x y e₁ e₂ e₃ e₄).placed p (run a sz j z).initial r
    (fun k e => far k (Fin.ext (e.trans (dest_pos a sz j k).symm)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
