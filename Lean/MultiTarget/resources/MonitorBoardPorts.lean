import MonitorBoardStartFrame
import MonitorTraceRouting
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

namespace Compact.Detector
open AddressWire.Install (Moves)
open WideRead.Board (outcome before)
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j
local notation "Reg" => Register p (WideRead.span p W Q S)
local notation "target" => AddressWire.Space p (d+1)

local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "inj" => Coherent.Synth.place_inj (p:=p) (u:=U) W Q k₀ ℓ

open Compact.Placement (PortMap tailMap packBoard raw pins addr port aux)
open Physical.Suffix

open PublicGen (ofFamily)
open PublicGen.Traces (wire wire_val)
local notation "X" => ofFamily a sz
local notation "offset" => PublicGen.Expr.eval X (offsetExpr p) j
local notation "suffix₀" => WideRead.span p W Q S
local notation "src₀" => PublicGen.Expr.eval X (Routing.history p) j
local notation "dst₀" => PublicGen.Expr.eval X (Routing.right p) j
local notation "payload" => Packed.Tick.payloadWidth p W U (4*Q)
local notation "count" => 2*Q*Physical.entryWidth p W

private theorem first_bank (p : Profile) (inp : PublicGen.Input) (j : ℕ) :
    (PublicGen.Expr.port + PublicGen.Expr.selector (2*PublicGen.Expr.q)).eval inp j ≤
      (offsetExpr p).eval inp j := Nat.le_add_right _ _

theorem selector_zero (v : Reg) (i : Fin N) :
    (register a sz j z (placed a j (caps:=caps) v)).2 (wire d (portWidth p + i.val)) = false := by
  have start : portWidth p + N ≤ offset := first_bank p X j
  have stop : offset ≤ d := by rw [decomposition];exact Nat.le_add_right _ _
  apply initial_off
  intro b e
  have he := congrArg Fin.val e
  rw [wires_val,wire_val (show portWidth p+i.val < d by omega)] at he
  omega

def historyWire (i : Fin count) : Fin (D+1) :=
  WideRead.Board.src cap (WideRead.history p W Q S (u:=U) i)

private theorem sum_index (a b c g₀ e f k : ℕ) :
    (a+(b+(c+(g₀+(e+f)))))+k = a+(b+(c+(g₀+(e+(f+k))))) := by omega

theorem history_wire (i : Fin count) :
    wire d (src₀+i.val) = wires a sz j (historyWire a j (caps:=caps) i) := by
  have room : src₀+count ≤ d := (Routing.fits a sz j).copyRight
  apply Fin.ext
  rw [wire_val (show src₀+i.val < d by omega),wires_val]
  simp only [historyWire,WideRead.Board.src,WideRead.history,WideRead.wire,
    Fin.val_castAdd,Fin.val_castSucc,Fin.val_natAdd]
  exact sum_index offset (portWidth p) (Source.Translate.width p W) 1 (8*p.secBytes)
    (Physical.tableWidth p (addressWidth p) (2*(Q+Q))) i.val

/-- The source of every history CNOT is the corresponding record bit of
the live sparse state. No table or source transcript is printed here. -/
theorem history {n : ℕ} (le : n ≤ 2*Q) (y : Physical.Label p W n) (i : Fin count) :
    (register a sz j z (placed a j (caps:=caps) ((BitSparse.frame cx W Q S le).label y))).2
      (wire d (src₀+i.val)) = Physical.records (Physical.emptyEntry p W) (2*Q) y i := by
  rw [history_wire,initial_on]
  simp only [historyWire,WideRead.Board.before,Fetch.view,Equiv.coe_fn_mk,
    WideRead.Board.src,WideRead.history,WideRead.wire]
  erw [low]
  exact congrFun (WideRead.history_ok cx S z (fun _ => Stage.blank p) (Coherent.Synth.dummy p) le y) i

section
variable {A Dv : Type} {bit : A → Bool} {n m b pos : ℕ}

/-- A subword beginning at a known offset. -/
private def Window (l : PortMap A bit m) (pos : ℕ) (v : A → Bits n) :=
  ∀ x (i : Fin n) (k : Fin m), k.val = pos+i.val → l.put x k = v x i

variable {l : PortMap A bit m} {v : A → Bits n}

private theorem Window.left (c : Dv ↪ Bits b) (a : Window l pos v) :
    Window (l.left c) (b+pos) (fun x => v x.2) := by
  intro x i k
  refine Fin.addCases ?_ ?_ k
  · intro j h
    rw [Fin.val_castAdd] at h
    omega
  · intro j h
    rw [Fin.val_natAdd] at h
    exact (high (c x.1) (l.put x.2) j).trans (a x.2 i j (by omega))

private theorem Window.resize (e : m = b) (a : Window l pos v) :
    Window (l.resize e) pos v := by subst b; exact a

private theorem Window.first (c : Dv ↪ Bits b) :
    Window (l.left c) 0 (fun x => c x.1) := by
  intro x i k h
  have e : k = Fin.castAdd m i := Fin.ext (by rw [Fin.val_castAdd];omega)
  rw [e]
  exact low _ _ _

private theorem Window.at_reg (a : Window l pos v) (p : Profile) (x₀ x : A)
    (hz : v x₀ = (fun _ => false)) (fit : pos+n ≤ m) (i : Fin n) :
    (l.embed p x₀ x).2 (wire m (pos+i.val)) = v x i := by
  let j : Fin m := ⟨pos+i.val,by omega⟩
  have e : wire m (pos+i.val) = Fin.castAdd 1 j := Fin.ext (wire_val j.isLt)
  rw [e]
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false)
    (Fin.castAdd 1 j) = _
  rw [low,a x i j rfl,a x₀ i j rfl,hz]
  simp

end

private theorem right_eq :
    dst₀ = (portWidth p+N) +
      ((U*(p.secBytes*8)+((Figure5LimitedEncoding.bits p+p.secBytes*8)+
         (Figure5LimitedEncoding.bits p+p.secBytes*8))) +
        ((Figure5LimitedEncoding.bits p+p.secBytes*8) +
          ((keyBits p+rowBits p+(2*(Q+Q)+2))+((1+addressWidth p)+0)))) := by
  change (portWidth p+N) + ((U*(8*p.secBytes) + 3*(Figure5LimitedEncoding.bits p + 8*p.secBytes)) +
    ((keyBits p+rowBits p+(2*(Q+Q)+2))+(1+addressWidth p))) = _
  rw [Nat.mul_comm p.secBytes 8]
  omega

private theorem pins_window :
    Window (layoutBoard a sz j) dst₀ (fun x => pins p W U Q x.2.2.2.2.2.1) := by
  rw [right_eq]
  unfold layoutBoard
  apply Window.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (raw (rowBits p))
  let t := Window.first (l:=tail) (pins p W U Q)
  let u := (t.left (addr (addressWidth p))).left (Placement.scan p (2*(Q+Q)+2))
  exact ((u.left (port p)).left (aux p U)).left (UniformGate.binary p N)

theorem read_payload (x : Z) (i : Fin payload) :
    (register a sz j z x).2 (wire d (dst₀+i.val)) =
      pins p W U Q x.2.2.2.2.2.1 i := by
  refine (pins_window a sz j).at_reg p (run a sz j z).initial x ?_ (Routing.fits a sz j).swapRight i
  rw [run_eq]
  rfl

def rankPin (i : F₀) : Fin payload :=
  ((Rank.enum (Pulse.Payload.Pin p W U (4*Q))).symm.trans
    (finCongr (Pulse.Payload.pin_count p W U (4*Q)))) i

theorem read_pin (x : Z) (i : F₀) :
    (register a sz j z x).2 (wire d (dst₀+(rankPin a j i).val)) =
      x.2.2.2.2.2.1 i := by
  rw [read_payload]
  let e := (Rank.enum (Pulse.Payload.Pin p W U (4*Q))).symm.trans
    (finCongr (Pulse.Payload.pin_count p W U (4*Q)))
  exact congrArg x.2.2.2.2.2.1 (e.symm_apply_apply i)

section
variable {A Dv : Type} {bit : A → Bool} {n m b pos : ℕ}
variable {l : PortMap A bit m}

/-- Only a single specified interval may differ in the two encodings. -/
private def Frozen (l : PortMap A bit m) (pos n : ℕ) (x y : A) :=
  ∀ k : Fin m, k.val < pos ∨ pos+n ≤ k.val → l.put x k = l.put y k

private theorem Frozen.left (c : Dv ↪ Bits b) {x y : Dv × A}
    (head : x.1 = y.1) (a : Frozen l pos n x.2 y.2) :
    Frozen (l.left c) (b+pos) n x y := by
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro i _
    exact (low (c x.1) (l.put x.2) i).trans
      ((congrArg (fun z => c z i) head).trans (low (c y.1) (l.put y.2) i).symm)
  · intro i hi
    rw [Fin.val_natAdd] at hi
    exact (high (c x.1) (l.put x.2) i).trans
      ((a i (by omega)).trans (high (c y.1) (l.put y.2) i).symm)

private theorem Frozen.resize (e : m = b) {x y : A}
    (a : Frozen l pos n x y) : Frozen (l.resize e) pos n x y := by subst b; exact a

private theorem Frozen.first (c : Dv ↪ Bits b) {x y : Dv × A}
    (tail : x.2 = y.2) : Frozen (l.left c) 0 b x y := by
  intro k
  refine Fin.addCases ?_ ?_ k
  · intro i hi
    rw [Fin.val_castAdd] at hi
    omega
  · intro i _
    exact (high (c x.1) (l.put x.2) i).trans
      ((congrArg (fun z => l.put z i) tail).trans (high (c y.1) (l.put y.2) i).symm)

private theorem Frozen.at_reg {x y : A} (a : Frozen l pos n x y)
    (p : Profile) (x₀ : A) (i : Fin (m+1)) (off : i.val < pos ∨ pos+n ≤ i.val) :
    (l.embed p x₀ x).2 i = (l.embed p x₀ y).2 i := by
  change concat ((fun k => xor (l.put x k) (l.put x₀ k)),fun _ : Fin 1 => false) i =
    concat ((fun k => xor (l.put y k) (l.put x₀ k)),fun _ : Fin 1 => false) i
  revert off
  refine Fin.addCases ?_ ?_ i
  · intro k hk
    rw [low,low,a k hk]
  · intro k _
    rw [high,high]

private theorem selector_window (p : Profile) (n : ℕ) :
    Window (l.left (binary p n)) (portWidth p) (fun x => x.1.2) := by
  intro x i k hk
  have e : k = Fin.castAdd m (Fin.natAdd (portWidth p) i) := Fin.ext hk
  rw [e]
  exact (low (binary p n x.1) (l.put x.2) _).trans
    (high (portCode p x.1.1) x.1.2 i)

end

def pinsSet (x : P) (v : F₀ → Bool) : P := (x.1,x.2.1,v,x.2.2.2)

def word (x : P) := (link a sz j z x).2.2

theorem pins_frame (x : P) (v : F₀ → Bool) (i : Fin (d+1))
    (off : i.val < dst₀ ∨ dst₀+payload ≤ i.val) :
    word a sz j z (pinsSet a j (caps:=caps) x v) i = word a sz j z x i := by
  have frozen : Frozen (layoutBoard a sz j) dst₀ payload
      (initial p N,zero p U,clear p,pinsSet a j (caps:=caps) x v)
      (initial p N,zero p U,clear p,x) := by
    rw [right_eq]
    unfold layoutBoard
    apply Frozen.resize
    unfold packBoard
    dsimp only
    iterate 5 refine Frozen.left _ rfl ?_
    exact Frozen.first _ rfl
  exact frozen.at_reg p (run a sz j z).initial i off

theorem selector_clear (x : P) (i : Fin N) :
    word a sz j z x (wire d (portWidth p+i.val)) = false := by
  have win : Window (layoutBoard a sz j) (portWidth p) (fun x => x.1.2) := by
    unfold layoutBoard
    apply Window.resize
    exact selector_window p N
  have room : portWidth p+N ≤ d := by
    rw [placeWidth_eq];exact Nat.le_add_right (selectorBits p W U cap Q) _
  have hz : (run a sz j z).initial.1.2 = (fun _ => false) := by rw [run_eq];rfl
  exact win.at_reg p (run a sz j z).initial (initial p N,zero p U,clear p,x) hz room i

theorem history_signals (x : P) (i : Fin count) :
    word a sz j z x (wire d (src₀+i.val)) = Coherent.Pins.signals W Q k₀ ℓ le_rfl x.2.2.2.2 i := by
  have slot : Coherent.Pins.atSlot p W Q le_rfl i = i := finProdFinEquiv.apply_symm_apply i
  rw [history_wire]
  unfold word link Wired.embed
  rw [read]
  simp only [board,WideRead.Board.view,Wide.Common.view,Wide.Common.exchange,
    Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Fetch.view,Equiv.coe_fn_mk,
    historyWire,WideRead.Board.src,WideRead.history,WideRead.wire]
  erw [low]
  simp only [Coherent.Pins.signals,slot] <;> rfl

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free
