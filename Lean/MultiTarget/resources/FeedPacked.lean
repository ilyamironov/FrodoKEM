import RouteBoard
import FeedBoard
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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

open Compact.Placement Physical.Suffix
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs
local notation "next₀" => step a j (caps:=caps)
local notation "sig" => tag a sz j
local notation "target" => dst a sz j
local notation "tap" => Route.wire a sz j

omit hu hc in
private theorem protected_bits (i : Fin M) (x : board₀) :
    Frame (layoutBoard a sz j).put (fun k => scanStart p U N + (dstIndex p k).val)
      (anc (next₀ i x)) (anc x) := by
  simp only [start_assoc]
  unfold layoutBoard
  apply Frame.resize
  unfold packBoard
  dsimp only
  iterate 3 refine Frame.left _ rfl ?_
  iterate 3 refine Frame.first ?_ _ rfl
  exact shift_frame p (src x.2.2.2.2 i) x.2.2.1.1.1

/-- All work coordinates outside the seed field are unchanged. -/
theorem unchanged (i : Fin M) (x : board₀) (r : Fin (D+1)) (away : ∀ k, r ≠ target k) :
    (pack (next₀ i x)).2.2 r = (pack x).2.2 r :=
  (protected_bits a sz j i x).placed p (run a sz j z).initial r
    (fun k e => away k (Fin.ext e))

/-- The scan starts on an expansion address. In the XOR-relative
    encoding the wire therefore stores the negation of the tag. -/
theorem tag_read (x : board₀) :
    (!(pack x).2.2 sig) = publicAddr p x.2.2.1.1.1 (tagIndex p) := by
  have init : (run a sz j z).initial.2.2.2.1.1.1 =
      Sum.inr (Arithmetic.QSelected.zero _) := by rw [run_eq]; rfl
  have e : (pack x).2.2 sig =
      (publicAddr p x.2.2.1.1.1 (tagIndex p) ^^
       publicAddr p (run a sz j z).initial.2.2.2.1.1.1 (tagIndex p)) :=
    masked_bit (addr_field a sz j (tagIndex p)) p (run a sz j z).initial (anc x) _ rfl
  rw [e,init]
  have one : publicAddr p (.inr (Arithmetic.QSelected.zero _)) (tagIndex p) = true := by
    change concat ((fun _ : Fin 1 => true),
      concat ((fun _ : Fin (8*p.seedSEBytes) => false),bytes p.seedSEBytes (Arithmetic.QSelected.zero _)))
      (Fin.castAdd _ (0 : Fin 1)) = true
    rw [low]
  rw [one,Bool.xor_true,Bool.not_not]

private theorem masked_shift (u v b c d m : Bool) :
    ((u ^^ (v && ((b && c) && d))) ^^ m) =
      ((u ^^ m) ^^ ((v && (b && c)) && d)) := by
  rw [Bool.and_assoc v (b && c) d,Bool.xor_right_comm]

theorem dst_change (i : Fin M) (x : board₀) (k : Fin (8*p.seedSEBytes)) :
    (pack (next₀ i x)).2.2 (target k) =
      ((pack x).2.2 (target k) ^^
        (((!(pack x).2.2 sig) &&
            ((pack x).2.2 (tap i (.slot (.inl ()))) &&
             (pack x).2.2 (tap i (.slot (.inr (.inr (.inl ()))))))) &&
          (pack x).2.2 (tap i (.slot (.inr (.inr (.inr (BitSparse.Packed.reverseBytes _ k)))))))) := by
  have field (y : board₀) : (pack y).2.2 (target k) =
      (publicAddr p y.2.2.1.1.1 (dstIndex p k) ^^
       publicAddr p (run a sz j z).initial.2.2.2.1.1.1 (dstIndex p k)) :=
    masked_bit (addr_field a sz j (dstIndex p k)) p (run a sz j z).initial (anc y) _ rfl
  have hs : (next₀ i x).2.2.1.1.1 = SynthScan.shift (src x.2.2.2.2 i) x.2.2.1.1.1 := rfl
  let slot := fun b => values a j (caps:=caps) i x (.slot b)
  have hs' : src x.2.2.2.2 i = (RowCheck.unpack p (SynthScan.unpackSlot p slot)).2.2 := rfl
  rw [field,field,hs,tag_shift,hs',seed_bits,tag_read]
  simp only [wire_value]
  exact masked_shift _ _ _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
