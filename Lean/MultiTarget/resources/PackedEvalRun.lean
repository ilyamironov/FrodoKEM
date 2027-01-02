import PackedEvalInput
import PackedDetectorRun
import QOracle

/-! The controller is a clean XOR device on physical history records. The
remaining function supplying detector inputs is specified separately. Its
private oracle calls and data movement are not part of the controller bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k : ℕ}


open Hardware PrivateCoins Assembly MatrixOracle QuantumChallengeCell RewindAmplify Wire Routed
open Structural.Control StructPort.Route
variable {t N : ℕ}

def unaddress (r : Bits (addressWidth p)) : Derive p :=
  let v := (@concat (8*p.secBytes) (8*p.secBytes+8*p.saltBytes)).symm r
  let a := (@concat (8*p.secBytes) (8*p.saltBytes)).symm v.2
  (Arithmetic.unpackBytes _ v.1,Arithmetic.unpackBytes _ a.1,Arithmetic.unpackBytes _ a.2)

def unselect (r : AddrPin p → Bool) : Option (Derive p) :=
  let a := (@concat 1 (addressWidth p)).symm r
  if a.1 0 then some (unaddress a.2) else none

theorem unaddress_ok (v : Derive p) : unaddress (Physical.address p v) = v := by
  rcases v with ⟨a,b,c⟩
  change unaddress (concat (bytes _ a,concat (bytes _ b,bytes _ c))) = _
  simp only [unaddress,Equiv.symm_apply_apply,Arithmetic.unpack_bytes]

theorem unselect_ok (v : Option (Derive p)) :
    unselect (Physical.optional (Physical.address p) v) = v := by
  rcases v with _|v
  · change unselect (p:=p) (concat ((fun _ => false),fun _ => false)) = _
    simp [unselect]
  · change unselect (p:=p) (concat ((fun _ => true),Physical.address p v)) = _
    simp [unselect,unaddress_ok]

variable [NeZero u]

def restore (f : EndPin p w u → Bool) : Decision p w u :=
  if f (.inl 0) then .transform
  else if f (.inl 1) then
    .request (readHot fun j => f (.inr (.inr (.inl j))))
      (ciphertext fun j => f (.inr (.inr (.inr (.inl j)))))
      (unselect fun j => f (.inr (.inr (.inr (.inr j)))))
  else
    let i := readHot (fun j : Fin (w+1) => f (.inr (.inl j)))
    if f (.inr (.inl i)) then .result i else .reject

theorem restore_ok (y : Decision p w u) : restore (endBit y) = y := by
  cases y <;> simp [restore,endBit,Adaptive.read_ok,ciphertext_roundtrip,unselect_ok]

variable (d : Public p u c) (e : Physical.Entry p w) (idx : Option ℕ)
    (n : ℕ) (ops : List (Opcode p))

abbrev Placement (N : ℕ) :=
  Wiring (HistoryPin p w n) (EndPin p w u) (controller d e idx n ops).Room N

def gates (a : Placement d e idx n ops N) : List (Op p N) :=
  ((controller d e idx n ops).emit a (Header p)).map Op.localGate

theorem primitives (a : Placement d e idx n ops N) (h : ops.length ≤ t) (q : ℕ) :
    blockPhysical q (gates d e idx n ops a) ≤ totalTime p w u c t + 1 := by
  have g := (controller d e idx n ops).length a (Header p)
  have b := (controller_cost d e idx n ops h).1
  rw [gates,physical_eq,price_eq ((controller d e idx n ops).plain a _)]
  omega

def wiresNeeded := n * Physical.entryWidth p w +
  (answerWidth p w u + (controller d e idx n ops).bits)

def placement : Placement d e idx n ops (wiresNeeded d e idx n ops) := by
  let dev := controller d e idx n ops
  letI := dev.finite
  letI := dev.rank
  let E := HistoryPin p w n ⊕ EndPin p w u ⊕ dev.Room
  have h : Fintype.card E = wiresNeeded d e idx n ops := by
    rw [show Fintype.card E = _ from Fintype.card_sum, Fintype.card_sum, end_size,
      Fintype.card_fin]
    rfl
  exact Wiring.fromEquiv ((Rank.enum E).symm.trans (finCongr h))

theorem workspace (h : ops.length ≤ t) :
    wiresNeeded d e idx n ops ≤ n * Physical.entryWidth p w +
      (answerWidth p w u + scratch p w u c t) := by
  exact Nat.add_le_add_left (Nat.add_le_add_left (controller_cost d e idx n ops h).2 _) _

theorem pull (a : Placement d e idx n ops N) (h : Tape p) (T : Table p)
    (x : Register p N) (clean : ∀ j, x.2 (a.tmp j) = false)
    (z : Physical.Label p w n) (hx : x.2 ∘ a.src = Physical.records e n z) :
    Fetch.Pull h T (gates d e idx n ops a) x
      (Hardware.add a.dst x (endBit (select d ops idx z))) := by
  intro ψ
  have eq := (controller d e idx n ops).ok a x clean ψ
  rw [hx,selector_ok] at eq
  rw [gates,block_eq]
  exact eq

/-- Only this interface remains between the two concrete gate lists.
The function uses the visible work, the slot data, and the selected
decision. Its evaluation as a Lean function is not a gate realization. -/
def prepareDetector (V : View p u c) (m : Slot u c → Field p) (b : Field p)
    (x : Physical.Label p w n) (f : EndPin p w u → Bool) : PackedDetector.Input p u c w → Bool :=
  PackedDetector.bundle V m b x (resolve V (restore f))

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users l) cap) (h : Tape p) (T : Table p)
    (m : Slot (users l) cap → Field p)

def bitsOut (i : Option ℕ) (x : Physical.Label p (work l) (Joint.programs a l cap z h T).height) :=
  let e := Physical.emptyEntry p (work l)
  let H := 2*a.uniform.time l
  (selector (rows z) e i H (output a l z.1.keys)).eval (Physical.records e H x)

theorem bitsOut_ok (i : Option ℕ)
    (x : Physical.Label p (work l) (Joint.programs a l cap z h T).height) :
    let r := Joint.programs a l cap z h T
    let e := Physical.emptyEntry p (work l)
    let H := 2*a.uniform.time l
    bitsOut a l cap z h T i x = endBit
      (select (rows z) (output a l z.1.keys) i (Stage.pad e r.height H x)) := by
  intro r e H
  have eq : Physical.records e H x = Physical.records e H (Stage.pad e r.height H x) := by
    funext j
    simp only [Physical.records]
    erw [Stage.pad_history e x r.fits]
  change (selector (rows z) e i H _).eval (Physical.records e H x) = _
  rw [eq,selector_ok]

theorem readout_iff (base : Ietf.Primitives) (i : Option ℕ)
    (x : Physical.Label p (work l) (Joint.programs a l cap z h T).height) :
    let r := Joint.programs a l cap z h T
    let V := Stage.context z h T
    (PackedDetector.circuit p (users l) cap (work l)).eval
      (prepareDetector r.height V m (Classical.arbitrary _) x (bitsOut a l cap z h T i x)) =
      true ↔ Control.Structural.test m r.tree r.height i x := by
  intro r V
  let e := Physical.emptyEntry p (work l)
  let H := 2*a.uniform.time l
  have bx := bitsOut_ok a l cap z h T i x
  obtain ⟨_,fit⟩ := Stage.generated_fit a l cap z base h T
  rw [prepareDetector,bx,restore_ok,PackedDetector.result_ok]
  have eq : ∀ y, result V m (Classical.arbitrary _) x y =
      result V m (Classical.arbitrary _) (Stage.pad e r.height H x) y := by
    intro y
    simp only [result]
    erw [Stage.pad_visible e x r.fits]
  rw [eq]
  exact (checked_iff a l cap z h T m i (Stage.pad e r.height H x)).trans
    (Stage.test_pad m e _ fit r.fits x i)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
