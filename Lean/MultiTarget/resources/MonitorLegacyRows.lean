import SlimReplay
import ReaderFive

/-! Replace all source-program scans in the wide monitor by scans over
the letters emitted by the source transition table. The length affects
both the initial register image and the suffix width of *every* layer.
The leaf reader only receives a branch ordinal and needs no source scan. -/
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
set_option warn.classDefReducibility false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]


namespace Restricted
open Guard.Init (cell cell_eq stamp same_position)

variable {s : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def stepItem (m : Dynamic.Task) (src : Counter (packetInput p U C true) 7 s) :
    Located p U C 7 :=
  let z := Counter.reg (input:=packetInput p U C true) (d:=7) ⟨1,by decide⟩
  let size := PublicGen.Slim.count a sz 7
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
          (Stage.empty p (W n)) (Guard.Init.pass m (atReg 2 (r.drop 2).tail.tail))
          (atReg 1 (r.drop 2).tail.tail) i) := by
  simp only [stepItem,Streaming.Formula.Item.choose,Streaming.Formula.Item.bit,
    Streaming.Formula.Item.ofScan,decide_eq_true_eq,h]
  cases i with
  | inl j =>
    rw [Rank.position_inl,ite_eq_left (Rank.position_lt _),Pulse.start]
    exact cell_eq a sz (PublicGen.Slim.count a sz 7) src (Counter.reg ⟨1,by decide⟩) false
      (Counter.const 0) n x r j h
  | inr j =>
    rw [Rank.position_inr,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,Pulse.start,plan,Pulse.active]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,same_position])

def stepReader (m : Dynamic.Task) : BatchAt p U C 5 (Guard.Init.step a m) :=
  Streaming.Formula.Batch.ranged (pinCount a sz (PublicGen.Slim.count a sz 5))
    (by
      intro n x r t i
      let J := Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (a.code n x.1.keys).length
      exact congrArg (t+·) (Rank.position_enum (A:=J) i))
    (fun src => stepItem a sz m src) (by
      intro s src n x r _ i hi
      let J := Pulse.Pin p (W n) (U n) (C n) (4*a.uniform.time n) (a.code n x.1.keys).length
      exact stepValue a sz m src n x r (Rank.enum J i) (hi.trans (Rank.position_enum (A:=J) i).symm))

def testReader (probe : Bool) : BatchAt p U C 5 (Guard.Init.test a probe) :=
  Streaming.Formula.Batch.ranged (cellCount a sz (PublicGen.Slim.count a sz 5))
    (by
      intro n x r t i
      let J := Cell p (W n) (U n) (C n) (a.code n x.1.keys).length
      exact congrArg (t+·) (Rank.position_enum (A:=J) i))
    (fun src => cell a sz (PublicGen.Slim.count a sz 7) src (Counter.reg ⟨1,by decide⟩) probe
      (Counter.reg ⟨6,by decide⟩)) (by
      intro s src n x r _ i hi
      let J := Cell p (W n) (U n) (C n) (a.code n x.1.keys).length
      have e := cell_eq a sz (PublicGen.Slim.count a sz 7) src (Counter.reg ⟨1,by decide⟩) probe
        (Counter.reg ⟨6,by decide⟩) n x r (Rank.enum J i) (hi.trans (Rank.position_enum (A:=J) i).symm)
      rw [show atReg 6 r = atReg 2 (r.drop 2).tail.tail by simp [atReg,List.getElem?_drop]] at e
      exact e)

def setup (m : Dynamic.Task) : BatchAt p U C 5 (fun n v r =>
    start p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r.tail.tail)
      (a.code n v.1.keys).length) := by
  cases m with
  | boot => exact stepReader a sz .boot
  | pre => exact stepReader a sz .pre
  | post => exact stepReader a sz .post
  | probe => exact testReader a sz true
  | finalTest => exact testReader a sz false

def advance (task : Dynamic.Task) (op : Source.Opcode p) : BatchAt p U C 5 (fun n v r =>
    step p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request task r.tail.tail)
      (Layers.pending (a.code n v.1.keys).length r) op) := by
  let suffix := PublicGen.Slim.remaining a sz 3
  let addr := Counter.reg (input:=packetInput p U C true) (d:=3) ⟨0,by decide⟩
  cases task with
  | boot | pre | post => exact pulseStep a sz suffix addr.weaken.weaken op
  | probe | finalTest => exact directStep a sz suffix op


def rows (m : Dynamic.Task) : Rows a C m where
  setup := Restricted.setup a sz m
  advance := Restricted.advance a sz m
  finish := Guard.finish a sz m

variable [LinearOrder (Derive p)]

def layers {m : Dynamic.Task} (load : Preparation a C) (rs : Rows a C m) :
    Dynamic.DeviceLayers a sz m where
  stack n v r := stack (W n) (a.uniform.time n) v (Dynamic.request m r) (a.code n v.1.keys)
  last n _ r := row (last p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r))
  reader := PublicGen.Slim.replayRows a sz
    (pre:=fun n v _ => row (front (W n) (a.uniform.time n) v))
    (init:=fun n v r => row (start p (W n) (U n) (C n) (a.uniform.time n)
      (Dynamic.request m r) (a.code n v.1.keys).length))
    (step:=fun n _ r => order p (W n) (U n) (C n) (a.uniform.time n) (Dynamic.request m r))
    (Layers.Row.batch reverseTag rfl load) (Layers.Row.batch reverseTag rfl rs.setup)
    (fun op => Layers.Row.batch reverseTag rfl (rs.advance op))
    (Layers.Row.batch reverseTag rfl rs.finish)
  realizes := (Guard.layers a sz load rs).realizes

def kernels : Dynamic.Kernels a sz :=
  Dynamic.fromLayers a sz (fun m => layers a sz (preparation a sz) (rows a sz m))
    (Dynamic.leafReader a sz)

def readers : Indexing a sz := Dynamic.build a sz (kernels a sz)

end Restricted
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
