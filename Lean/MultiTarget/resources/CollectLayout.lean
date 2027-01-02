import RouteBoardFields
import FeedBoard
import MonitorOracle
import SelectBank
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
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
open Figure5LimitedEncoding (bits)
local notation "base₀" => OracleKernel.selectBits.eval X j
local notation "aux₀" => OracleKernel.auxBits.eval X j

local notation "field₀" => Fin (p.secBytes*8)

/-- The private reply wires are exactly the output of the existing direct oracle. -/
def src (k : field₀) : Fin (D+1) := OracleKernel.directDst a sz j k

/-- The digest bank is laid out one contiguous field per user. -/
def dst (i : Fin U) (k : field₀) : Fin (D+1) :=
  ⟨bankPos p N i.val k,Nat.lt_succ_of_lt (bank_field a sz j i k).fits⟩

omit hu hc in
theorem dst_pos (i : Fin U) (k : field₀) :
    (dst a sz j i k).val = bankPos p N i.val k := rfl

omit hu hc in
theorem dst_inj (i : Fin U) : Function.Injective (dst a sz j i) := by
  intro k l e
  have v := congrArg Fin.val e
  rw [dst_pos,dst_pos,bankPos,bankPos] at v
  exact Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel v))

omit hu hc in
private theorem src_pos (k : field₀) :
    (src a sz j k).val = base₀ + (aux₀ + (bits p + k.val)) := by
  rw [src,OracleKernel.directDst,OracleKernel.last_val,directPlan]
  dsimp only [id]
  erw [OracleKernel.resize_dst]
  rfl

omit hu hc in
theorem apart (i : Fin U) (k l : field₀) : src a sz j k ≠ dst a sz j i l := by
  have h := (bank_access p U i l).fits
  intro e
  have v := congrArg Fin.val e
  rw [src_pos,dst_pos,bankPos] at v
  change portWidth p + N + (U*(p.secBytes*8) +
    ((bits p+p.secBytes*8)+(bits p+p.secBytes*8)) + (bits p + k.val)) = _ at v
  omega

omit hu hc in
private theorem src_field (b : field₀) :
    Access (layoutBoard a sz j).put (base₀ + (aux₀ + (bits p + b.val)))
      (fun x => x.2.2.1.2 b) := by
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let core := (tail.left (Placement.pins p W U Q)).left (addr (addressWidth p))
  let hw := core.left (Placement.scan p M)
  let t := ((raw_access b).second (privateAddr p)).first hw.put
  exact (t.second (aux p U)).second (UniformGate.binary p N)

theorem src_read (x : board₀) (k : field₀) :
    (pack x).2.2 (src a sz j k) = x.1.2 k := by
  have zero : (run a sz j z).initial.2.2.1.2 k = false := by rw [run_eq]; rfl
  exact (src_field a sz j k).get p (run a sz j z).initial (anc x) zero _ (src_pos a sz j k)

theorem dst_read (i : Fin U) (x : board₀) (k : field₀) :
    (pack x).2.2 (dst a sz j i k) = x.2.1 i k :=
  bank_value a sz j z x i k _ rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
