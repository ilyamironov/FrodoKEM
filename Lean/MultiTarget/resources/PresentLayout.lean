import FeedBoard
import MonitorOracle
import SelectBank
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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

/-- The private input of the existing direct oracle is the destination of present. -/
def pin (k : Fin (bits p)) : Fin (D+1) := OracleKernel.directSrc a sz j k

omit hu hc in
private theorem pin_pos (k : Fin (bits p)) :
    (pin a sz j k).val = base₀ + (aux₀ + k.val) := by
  rw [pin,OracleKernel.directSrc,Fin.val_castAdd,directPlan]
  dsimp only [id]
  erw [OracleKernel.resize_src]
  rfl

omit hu hc in
theorem pin_inj : Function.Injective (pin a sz j) := by
  intro k l h
  have v := congrArg Fin.val h
  rw [pin_pos,pin_pos] at v
  exact Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel v))

omit hu hc in
private theorem addr_field (b : Fin (bits p)) :
    Access (layoutBoard a sz j).put (base₀ + (aux₀ + b.val))
      (fun x => privateAddr p x.2.2.1.1 b) := by
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let core := (tail.left (Placement.pins p W U Q)).left (addr (addressWidth p))
  let hw := core.left (Placement.scan p M)
  have h : Access (privateAddr p) b.val (fun x => privateAddr p x b) := by
    refine ⟨b.isLt,?_⟩
    intro x k hk
    exact congrArg (privateAddr p x) (Fin.ext hk)
  let t := (h.first (Placement.raw (p.secBytes*8))).first hw.put
  exact (t.second (aux p U)).second (UniformGate.binary p N)

/-- Read the private port relative to the initial word, including its mask. -/
theorem pin_read (x : board₀) (k : Fin (bits p)) :
    (pack x).2.2 (pin a sz j k) =
      (privateAddr p x.1.1 k ^^ privateAddr p (clear p).1 k) := by
  have init : (run a sz j z).initial.2.2.1.1 = (clear p).1 := by rw [run_eq]; rfl
  have h := Feed.masked_bit (addr_field a sz j k) p (run a sz j z).initial (anc x)
    (pin a sz j k) (pin_pos a sz j k)
  exact h.trans (congrArg (fun t => privateAddr p x.1.1 k ^^ privateAddr p t k) init)

local notation "op₀" => SelectScan.present a j z

private theorem protected_bits (i : Fin U) (x : board₀) :
    Feed.Frame (layoutBoard a sz j).put (fun k : Fin (bits p) => base₀+(aux₀+k.val))
      (anc (op₀ i x)) (anc x) := by
  unfold layoutBoard
  apply Feed.Frame.resize
  unfold packBoard
  dsimp only
  iterate 2 refine Feed.Frame.left _ rfl ?_
  iterate 2 refine Feed.Frame.first ?_ _ rfl
  intro k hk
  exact (hk k rfl).elim

/-- Every other wire, including the spare bit, is preserved. -/
theorem outside (i : Fin U) (x : board₀) (r : Fin (D+1)) (far : ∀ k, r ≠ pin a sz j k) :
    (pack (op₀ i x)).2.2 r = (pack x).2.2 r :=
  (protected_bits a sz j z i x).placed p (run a sz j z).initial r
    (fun k e => far k (Fin.ext (e.trans (pin_pos a sz j k).symm)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
