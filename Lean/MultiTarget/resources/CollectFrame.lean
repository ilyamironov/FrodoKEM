import CollectLayout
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

private theorem bank_frame (p : Profile) {u : ℕ} (i : Fin u) (x y : Bank p u)
    (eq : ∀ l, l ≠ i → x l = y l) :
    Feed.Frame (bank p u) (fun k : Fin (p.secBytes*8) => k.val+(p.secBytes*8)*i.val) x y := by
  intro r hr
  let v := finProdFinEquiv.symm r
  have e : r = finProdFinEquiv v := (finProdFinEquiv.apply_symm_apply r).symm
  have hi : v.1 ≠ i := by
    intro h
    apply hr v.2
    rw [← h]
    exact congrArg Fin.val e
  exact congrFun (eq v.1 hi) v.2

local notation "op₀" => SelectScan.collect a j (caps:=caps)

private theorem protected_bits (i : Fin U) (x : board₀) :
    Feed.Frame (layoutBoard a sz j).put (bankPos p N i.val)
      (anc (op₀ i x)) (anc x) := by
  unfold layoutBoard
  apply Feed.Frame.resize
  unfold packBoard bankPos
  dsimp only
  refine Feed.Frame.left _ rfl ?_
  refine Feed.Frame.first ?_ _ rfl
  refine Feed.Frame.first ?_ _ rfl
  refine bank_frame p i _ _ ?_
  intro l hl
  simp only [SelectScan.collect,Free.toggle,ite_eq_right hl]

/-- Every other user, the complete private port and the spare bit are preserved. -/
theorem outside (i : Fin U) (x : board₀) (r : Fin (D+1)) (far : ∀ k, r ≠ dst a sz j i k) :
    (pack (op₀ i x)).2.2 r = (pack x).2.2 r :=
  (protected_bits a sz j i x).placed p (run a sz j z).initial r
    (fun k e => far k (Fin.ext (e.trans (dst_pos a sz j i k).symm)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
