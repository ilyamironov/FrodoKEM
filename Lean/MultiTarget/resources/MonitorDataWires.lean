import MonitorDataSource
import MonitorDataPrint

/-! The pulse target bits, data and scratch on the loaded register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical GHS5

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "Z" => Physical.emptyEntry p (widths j)
local notation "d" => placeWidth a sz j
local notation "rounds" => fun i => 2^logWindow (UniformGate.probes a i)

local notation "X" => PublicGen.ofFamily a sz
local notation "W" => widths j
local notation "U" => users j
local notation "Q" => a.uniform.time j
local notation "cx" => BitRecord.Select.direct p
local notation "S" => BitSparse.Packed.reserveSize p W Q (SynthField.need p W)
local notation "D" => WideRead.Board.width p W U (caps j) Q S
local notation "pos" => PublicGen.Expr.eval X (targetOffset p) j
local notation "start" => PublicGen.Expr.eval X (dataOffset p) j
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "right" => PublicGen.Expr.eval X (Routing.right p) j
local notation "pay" => PublicGen.Expr.payload.eval X j
local notation "at₀" => PublicGen.Traces.wire d
local notation "L" => loaded a sz j z h T
local notation "E" => Detector.layout a sz j z h T
open PublicGen (Expr)
open Physical.Suffix

private theorem four (a b c m n r : ℕ) :
    a+(b+(c+m))+n ≤ a+(b+(c+(m+(n+r)))) := by omega

theorem payload_before : right+pay ≤ off := by
  let row := Expr.lit (rowBits p)
  exact four ((Expr.port+Expr.selector (2*Expr.q)).eval X j)
    ((Expr.u*Expr.out+3*(Expr.hash+Expr.out)).eval X j)
    ((1+(Expr.seed+Expr.seed)+row+Expr.slots).eval X j)
    ((1+Expr.addr).eval X j) pay ((row+(Expr.port+(Expr.port+3))).eval X j)

theorem target_before : pos < start := by
  have small : 20+(4*Q+1) < pay := by
    change 20+(4*Q+1) < 20+(4*Q+1)+3*(W+1)+2*Source.frameWidth p+U+
      Source.latchWidth p+(1+addressWidth p)+8*p.secBytes
    omega
  have e := payload_before a sz j
  change right+(20+(4*Q+1)) < off+(portWidth p+Source.Translate.spill p)
  omega

theorem data_end : start+(W+1) ≤ d := by
  have e := (Routing.fits a sz j).copyRight
  change off+(portWidth p+((Source.Translate.spill p+(W+1))+_)) + _ ≤ d at e
  change off+(portWidth p+Source.Translate.spill p)+(W+1) ≤ d
  omega

def workPin (k : Fin (W+1)) : Fin (D+1) :=
  WideRead.Board.src (caps j) (WideRead.work p W Q S (u:=U) k)

theorem data_location (k : Fin (W+1)) :
    at₀ (start+k.val) = Detector.wires a sz j (workPin a j (caps:=caps) k) := by
  have e := data_end a sz j
  apply Fin.ext
  rw [PublicGen.Traces.wire_val (show start+k.val < d by omega),Detector.wires_val]
  simp only [workPin,WideRead.Board.src,WideRead.work,WideRead.wire,
    Fin.val_castAdd,Fin.val_natAdd]
  change off+(portWidth p+Source.Translate.spill p)+k.val =
    off+(portWidth p+(Source.Translate.spill p+k.val))
  omega

variable (A : Pass) (i : ℕ) (x : Label p (widths j) (Routed.Joint.programs a j (caps j) z h T).height)

private theorem toggle_frame
    (v : Coherent.Synth.Hardware p W U Q (SynthField.need p W) (WideRead.Board.reserve p W U (caps j) Q))
    (b : Coherent.Pins.Code p W U Q → Bool)
    (k : Fin (d+1)) (ge : off ≤ k.val) :
    (Detector.link a sz j z (Select.toggle a j (caps:=caps) v b)).2.2 k =
      (Detector.link a sz j z v).2.2 k := by
  have e := Detector.pins_frame a sz j z v (fun r => v.2.2.1 r ^^ b r) k
    (.inr ((payload_before a sz j).trans ge))
  unfold Detector.word at e
  unfold Select.toggle
  exact e

theorem unchanged (k : Fin (d+1)) (ge : off ≤ k.val) :
    (L A i x).2.2 k = ((E).label x).2.2 k := by
  rw [loaded_eq,focus_eq]
  exact toggle_frame a sz j z _ _ k ge

theorem last_clean : (L A i x).2.2 (Fin.last d) = false := by
  have lim := Detector.decomposition a sz j
  rw [unchanged a sz j z h T A i x _ (by rw [Fin.val_last];omega),Detector.label]
  refine Detector.initial_off a sz j z _ _ ?_
  intro b e
  have step := congrArg Fin.val e
  rw [Detector.wires_val,Fin.val_last] at step
  omega

theorem data_read (k : Fin (W+1)) :
    (L A i x).2.2 (at₀ (start+k.val)) = workBit x k := by
  rw [data_location,unchanged a sz j z h T A i x _ (by
    rw [Detector.wires_val];exact Nat.le_add_right _ _),Detector.label]
  change (register a sz j z _).2 _ = _
  rw [Detector.initial_on]
  simp only [workPin,WideRead.Board.before,Fetch.view,Equiv.coe_fn_mk,
    WideRead.Board.src,WideRead.work,WideRead.wire]
  erw [low]
  exact WideRead.work_ok cx S z h T (R).fits x k

theorem target_read (k : Fin (W+1)) :
    (L A i x).2.2 (at₀ (pos+k.val)) =
      instruction a j z h T A i x (.inr (.inr (.inl (0,k)))) := by
  let r : Coherent.Pins.Code p W U Q := .inr (.inr (.inl (0,k)))
  have rank : (Detector.rankPin a j r).val = 20+((4*Q+1)+k.val) := by
    change Rank.position (r : Pulse.Payload.Pin p W U (4*Q)) = _
    simp [r,Rank.position_inr]
  have index : pos+k.val = right+(Detector.rankPin a j r).val := by
    rw [rank]
    change right+(20+(4*Q+1))+k.val = _
    omega
  rw [loaded_eq,index]
  unfold Detector.link Wired.embed
  rw [Detector.read_pin]
  change xor false (instruction a j z h T A i x r) = _
  rw [Bool.false_xor]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
