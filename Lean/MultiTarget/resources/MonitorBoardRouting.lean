import MonitorWindow
import MonitorBoardPorts
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Machine.Select
open AddressWire.Install (Moves)
open PublicGen (ofFamily Expr)
open PublicGen.Traces (transfer_frame transfer_src transfer_dst wire_val)
open private PublicGen.Traces.within from MonitorTraceBits
open Hardware
open Control.Structural (Pass)
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "d" => placeWidth a sz j
local notation "X" => ofFamily a sz
local notation "H" => 2*Q*Physical.entryWidth p W
local notation "Y" => Packed.Tick.payloadWidth p W U (4*Q)
local notation "L" => Routing.left.eval X j
local notation "D" => PublicGen.Expr.eval X (Routing.right p) j
local notation "src₀" => PublicGen.Expr.eval X (Routing.history p) j
local notation "wire₀" => Machine.wire a sz j
local notation "at₀" => PublicGen.Traces.wire d
local notation "word₀" => Detector.word a sz j z
local notation "cnot" => Routing.copyBits a sz j
local notation "swap₀" => Routing.swapBits a sz j
local notation "replace₀" => Detector.pinsSet a j (caps:=caps)
local notation "code₀" => a.code j (Wire.PublicData.keys (Prod.fst z))
local notation "fit₀" => a.uniform.length j (Wire.PublicData.keys (Prod.fst z))

private theorem gap : D+Y ≤ src₀ := by
  let row := Expr.lit (rowBits p)
  let select := Expr.port+Expr.selector (2*Expr.q)
  let ports := Expr.u*Expr.out+3*(Expr.hash+Expr.out)
  let front := 1+(Expr.seed+Expr.seed)+row+Expr.slots
  have grow (a b c g l m : ℕ) :
      a+(b+(c+g))+l ≤ a+(b+(c+(g+(l+m)))) := by omega
  exact (grow (select.eval X j) (ports.eval X j) (front.eval X j) ((1+Expr.addr).eval X j)
    (Expr.payload.eval X j) ((row+(Expr.port+(Expr.port+3))).eval X j)).trans
      (Nat.le_add_right _ _)

private theorem copy_frame (x : P) (v : F₀ → Bool) (i : Fin (d+1))
    (off : i.val < D ∨ D+Y ≤ i.val) :
    cnot (word₀ (replace₀ x v)) i = cnot (word₀ x) i := by
  have u := Routing.fits a sz j
  have gap₀ := gap a sz j
  have small : portWidth p+H+Y ≤ D := u.swapApart
  have left : portWidth p+H ≤ d := u.copyLeft
  have right : src₀+H ≤ d := u.copyRight
  by_cases ht : portWidth p ≤ i.val ∧ i.val < portWidth p+H
  · obtain ⟨r,hr,rfl⟩ := PublicGen.Traces.within left ht
    have both (s : Bits (d+1)) : cnot s (at₀ (portWidth p+r)) =
        (s (at₀ (portWidth p+r)) ^^ s (at₀ (src₀+r))) :=
      transfer_dst false u.copyRight u.copyLeft (Or.inr u.copyApart) s r hr
    have lo : (at₀ (portWidth p+r)).val < D := by
      rw [wire_val (show portWidth p+r < d by omega)];omega
    have hi : D+Y ≤ (at₀ (src₀+r)).val := by
      rw [wire_val (show src₀+r < d by omega)];omega
    rw [both,both,Detector.pins_frame a sz j z x v _ (.inl lo),
      Detector.pins_frame a sz j z x v _ (.inr hi)]
  have same (s : Bits (d+1)) : cnot s i = s i := by
    by_cases hs : src₀ ≤ i.val ∧ i.val < src₀+H
    · obtain ⟨r,hr,e⟩ := PublicGen.Traces.within right hs
      rw [e]
      exact transfer_src false u.copyRight u.copyLeft (Or.inr u.copyApart) s r hr
    exact transfer_frame false u.copyRight u.copyLeft s i (by
      change i.val < src₀ ∨ src₀+H ≤ i.val;omega) (by
      change i.val < portWidth p ∨ portWidth p+H ≤ i.val;omega)
  rw [same,same]
  exact Detector.pins_frame a sz j z x v i off

def mounted (x : P) := Routing.ports a sz j (word₀ x)
def localReg (x : P) : Register p N := ((initial p N).1, mounted a sz j z x ∘ wire₀)

/-- Moving the auxiliary payload changes only the payload interval
of the selector. This is true for arbitrary work-register contents. -/
theorem frame (x : P) (v : F₀ → Bool) (i : Fin (d+1))
    (off : i.val < L ∨ L+Y ≤ i.val) :
    mounted a sz j z (replace₀ x v) i = mounted a sz j z x i := by
  have u := Routing.fits a sz j
  have sep : L+Y ≤ D := u.swapApart
  have room : D+Y ≤ d := u.swapRight
  have lim : L+Y ≤ d := u.swapLeft
  unfold mounted
  rw [Routing.ports_apply,Routing.ports_apply]
  by_cases hit : D ≤ i.val ∧ i.val < D+Y
  · obtain ⟨r,hr,rfl⟩ := PublicGen.Traces.within room hit
    have act (s : Bits (d+1)) : swap₀ s (at₀ (D+r)) = s (at₀ (L+r)) :=
      transfer_dst true u.swapLeft u.swapRight (Or.inl u.swapApart) s r hr
    rw [act,act]
    apply copy_frame
    rw [wire_val (show L+r < d by omega)]
    omega
  have away : i.val < D ∨ D+Y ≤ i.val := by omega
  have act (s : Bits (d+1)) : swap₀ s i = s i :=
    transfer_frame true u.swapLeft u.swapRight s i off away
  rw [act,act]
  exact copy_frame a sz j z x v i away

theorem at_left (x : P) (i : Fin Y) :
    mounted a sz j z x (at₀ (L+i.val)) = Placement.pins p W U Q x.2.2.1 i := by
  have u := Routing.fits a sz j
  have sep : L+Y ≤ D := u.swapApart
  have lim : D+Y ≤ d := u.swapRight
  have above : L ≤ (at₀ (D+i.val)).val := by
    rw [wire_val (show D+i.val < d by omega)];omega
  have below : (at₀ (D+i.val)).val < src₀ := by
    have := gap a sz j
    rw [wire_val (show D+i.val < d by omega)];omega
  have copy : cnot (word₀ x) (at₀ (D+i.val)) = word₀ x (at₀ (D+i.val)) :=
    transfer_frame false u.copyRight u.copyLeft _ _ (.inl below) (.inr above)
  have swap : swap₀ (cnot (word₀ x)) (at₀ (L+i.val)) = cnot (word₀ x) (at₀ (D+i.val)) :=
    transfer_src true u.swapLeft u.swapRight (Or.inl u.swapApart) _ i.val i.isLt
  rw [mounted,Routing.ports_apply,swap,copy]
  exact Detector.read_payload a sz j z (initial p N,zero p U,clear p,x) i

theorem input (x : P) (i : Fin H) :
    (localReg a sz j z x).2 (Fin.castAdd (Y + Packed.Tick.space p W U cap (4*Q) Q) i) =
      Coherent.Pins.signals W Q k₀ ℓ le_rfl x.2.2.2.2 i := by
  let u := Routing.fits a sz j
  let k : Fin N := Fin.castAdd (Y + Packed.Tick.space p W U cap (4*Q) Q) i
  have sep : L+Y ≤ D := u.swapApart
  have lt : (wire₀ k).val < L := Nat.add_lt_add_left i.isLt _
  have lt' : (wire₀ k).val < D := lt.trans_le ((Nat.le_add_right _ _).trans sep)
  change Routing.ports a sz j (word₀ x) (wire₀ k) = _
  rw [Routing.ports_apply,Routing.swapBits,transfer_frame true u.swapLeft u.swapRight _ _
    (.inl lt) (.inl lt'),Machine.position]
  have copy : cnot (word₀ x) (at₀ (portWidth p+i.val)) =
      (word₀ x (at₀ (portWidth p+i.val)) ^^ word₀ x (at₀ (src₀+i.val))) :=
    transfer_dst false u.copyRight u.copyLeft (Or.inr u.copyApart) (word₀ x) i.val i.isLt
  have zero₀ := Detector.selector_clear a sz j z x k
  change cnot (word₀ x) (at₀ (portWidth p+i.val)) = _
  rw [copy]
  change word₀ x (at₀ (portWidth p+i.val)) = false at zero₀
  rw [zero₀,Bool.false_xor]
  exact Detector.history_signals a sz j z x i

theorem scratch (x : P) (i : Fin N) (hi : H+Y ≤ i.val) :
    (localReg a sz j z x).2 i = false := by
  let u := Routing.fits a sz j
  obtain ⟨l,m,_⟩ := Machine.segments a sz j
  have lt : (wire₀ i).val < D := (Nat.add_lt_add_left i.isLt (portWidth p)).trans_le l
  have above : L+Y ≤ (wire₀ i).val := by
    change portWidth p+H+Y ≤ portWidth p+i.val
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hi _
  have after : L ≤ (wire₀ i).val := (Nat.le_add_right _ _).trans above
  change Routing.ports a sz j (word₀ x) (wire₀ i) = _
  rw [Routing.ports_apply,Routing.swapBits,transfer_frame true u.swapLeft u.swapRight _ _
    (.inr above) (.inl lt),Routing.copyBits,transfer_frame false u.copyRight u.copyLeft _ _
    (.inl (lt.trans_le m)) (.inr after),Machine.position]
  exact Detector.selector_clear a sz j z x i

end Compact.Machine.Select
end
end Frodo.Security.SeedOnly.UniformGate.Free
