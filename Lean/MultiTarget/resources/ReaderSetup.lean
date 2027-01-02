import ReaderInitial

/-! The setup rows are emitted by one program for the whole family.
Both the time and the probe index come from the semantic registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet)
open NormalForm.BitCircuit Control.Structural
open Source.Adaptive.Readout Hardware
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

namespace Init
def sourceSize (d : ℕ) : Counter (packetInput p U C true) d
    (fun n x _ => (a.code n x.1.keys).length) := length a sz d

def pass : Dynamic.Task → ℕ → Pass
  | .pre,j => .pre j
  | .post,j => .post j
  | _,_ => .boot

def phaseIndex (m : Dynamic.Task) (b j : ℕ) :=
  match m with
  | .pre => min j b+1
  | .post => min j b+1+(b+2)
  | _ => b+2

theorem phase_eq (m : Dynamic.Task) (b j : ℕ) :
    Rank.position (Pulse.encode b (pass m j)) = phaseIndex m b j := by
  cases m <;> simp [phaseIndex,pass,Pulse.encode,Pulse.stopAt,
    Fintype.card_option,Fintype.card_fin]

theorem activeIndex (m : Dynamic.Task) (b i j : ℕ) :
    Rank.position (some (Pulse.clock b (pass m j) i 0)) =
      (b+1)*min i b + ((b+1)*(b+1))*phaseIndex m b j + 1 := by
  rw [Rank.position_some,Pulse.clock,Rank.position_pair,Rank.position_pair,
    phase_eq,Fintype.card_prod,Fintype.card_fin]
  simp only [Rank.position_fin,Pulse.stopAt,Nat.zero_min,Nat.zero_add]

def stamp (m : Dynamic.Task) : Counter (packetInput p U C true) 7 (fun n _ r =>
    Rank.position (some (Pulse.clock (4*a.uniform.time n)
      (pass m (atReg 2 (r.drop 2).tail.tail)) (atReg 1 (r.drop 2).tail.tail) 0))) :=
  let b := ticks (C:=C) a 7
  let u := b.add (Counter.const 1)
  let i := Counter.reg (input:=packetInput p U C true) (d:=7) ⟨5,by decide⟩
  let j := Counter.reg (input:=packetInput p U C true) (d:=7) ⟨6,by decide⟩
  let lo := (j.minimum b).add (Counter.const 1)
  let hi := b.add (Counter.const 2)
  let phase : Counter (packetInput p U C true) 7
      (fun n _ r => phaseIndex m (4*a.uniform.time n) (atReg 6 r)) := by
    cases m with
    | pre => exact lo
    | post => exact lo.add hi
    | _ => exact hi
  (((u.mul (i.minimum b)).add ((u.mul u).mul phase)).add (Counter.const 1)).congr (by
    intro n x r _
    rw [activeIndex]
    simp [atReg,List.getElem?_drop])

def step (m : Dynamic.Task) (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :=
  normal p (Pulse.start (b:=4*a.uniform.time n) (n:=2*a.uniform.time n) (u:=U n) (c:=C n)
    (k:=(a.code n x.1.keys).length) (Stage.empty p (W n)) (pass m (atReg 2 r.tail.tail))
    (atReg 1 r.tail.tail))

variable {s : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def stepItem (m : Dynamic.Task) (src : Counter (packetInput p U C true) 7 s) :
    Located p U C 7 :=
  let z := Counter.reg (input:=packetInput p U C true) (d:=7) ⟨1,by decide⟩
  let size := sourceSize a sz 7
  let b := cellCount a sz size
  .choose (Read.lt z b) (cell a sz size src z false (Counter.const 0))
    (.bit (formulaGates p) (Read.same (z.sub b) (stamp a m)))

theorem stepValue (m : Dynamic.Task) (src : Counter (packetInput p U C true) 7 s)
    (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (i : Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (a.code n x.1.keys).length)
    (h : atReg 1 r = Rank.position i) :
    (stepItem a sz m src).val n x r =
      plan p (Device.consecutive (s n x r))
        (Pulse.start (b:=4*a.uniform.time n) (n:=2*a.uniform.time n)
          (Stage.empty p (W n)) (pass m (atReg 2 (r.drop 2).tail.tail))
          (atReg 1 (r.drop 2).tail.tail) i) := by
  simp only [stepItem,Streaming.Formula.Item.choose,Streaming.Formula.Item.bit,
    Streaming.Formula.Item.ofScan,decide_eq_true_eq,h]
  cases i with
  | inl j =>
    rw [Rank.position_inl,ite_eq_left (Rank.position_lt _),Pulse.start]
    exact cell_eq a sz (sourceSize a sz 7) src (Counter.reg ⟨1,by decide⟩) false
      (Counter.const 0) n x r j h
  | inr j =>
    rw [Rank.position_inr,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,Pulse.start,plan,Pulse.active]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,same_position])

def stepReader (m : Dynamic.Task) : BatchAt p U C 5 (step a m) :=
  Streaming.Formula.Batch.ranged (pinCount a sz (sourceSize a sz 5))
    (by
      intro n x r t i
      let J := Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (a.code n x.1.keys).length
      exact congrArg (t+·) (Rank.position_enum (A:=J) i))
    (fun src => stepItem a sz m src) (by
      intro s src n x r _ i hi
      let J := Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (a.code n x.1.keys).length
      exact stepValue a sz m src n x r (Rank.enum J i) (hi.trans (Rank.position_enum (A:=J) i).symm))

def test (probe : Bool) (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :=
  normal p (prepare (n:=2*a.uniform.time n) (u:=U n) (c:=C n)
    (k:=(a.code n x.1.keys).length) (Stage.empty p (W n)) (query probe (atReg 2 r.tail.tail)))

def testReader (probe : Bool) : BatchAt p U C 5 (test a probe) :=
  Streaming.Formula.Batch.ranged (cellCount a sz (sourceSize a sz 5))
    (by
      intro n x r t i
      let J := Cell p (W n) (U n) (C n) (a.code n x.1.keys).length
      exact congrArg (t+·) (Rank.position_enum (A:=J) i))
    (fun src => cell a sz (sourceSize a sz 7) src (Counter.reg ⟨1,by decide⟩) probe
      (Counter.reg ⟨6,by decide⟩)) (by
      intro s src n x r _ i hi
      let J := Cell p (W n) (U n) (C n) (a.code n x.1.keys).length
      have e := cell_eq a sz (sourceSize a sz 7) src (Counter.reg ⟨1,by decide⟩) probe
        (Counter.reg ⟨6,by decide⟩) n x r (Rank.enum J i) (hi.trans (Rank.position_enum (A:=J) i).symm)
      rw [show atReg 6 r = atReg 2 (r.drop 2).tail.tail by simp [atReg,List.getElem?_drop]] at e
      exact e)

end Init

def setup (m : Dynamic.Task) : BatchAt p U C 5 (fun n v r =>
    start p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r.tail.tail)
      (a.code n v.1.keys).length) := by
  cases m with
  | boot => exact Init.stepReader a sz .boot
  | pre => exact Init.stepReader a sz .pre
  | post => exact Init.stepReader a sz .post
  | probe => exact Init.testReader a sz true
  | finalTest => exact Init.testReader a sz false

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
