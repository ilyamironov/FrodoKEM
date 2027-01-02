import PulseFull
import StageStart
import StreamRouted
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

/-! The structural stream has an indexed outer printer. The source
clock is used directly even when it is not a simple function of the
security parameter. What remains here is to produce the individual
tick and readout bodies on demand. -/
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Assembler (ins move literal)
open Routed (ScriptAt)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

private theorem startAt (i cap k : ℕ) [NeZero cap]
    (hk : Stage.need a i cap ≤ k) (steps : Stage.Steps a i cap k)
    (v : Packet p (U i) cap) :
    ins (launch p 0) = ins (Stage.pieces a i cap k hk steps v).start :=
  (Stage.start_eq p (innerWidth p (W i) (a.uniform.time i) k)).symm

def printStart : ScriptAt p U C 0 (fun i z _ => ins (((full p).blocks a sz i z).start)) :=
  (Streaming.Script.fixed (ins (launch p 0))).congr
    (fun i v _ _ => startAt a i (C i) ((full p).room a sz i)
      ((full p).fits a sz i) ((full p).steps a sz i) v)

def printMove {d : ℕ} (probe : List ℕ → Option ℕ) :
    ScriptAt p U C d (fun i z r =>
      move (p:=p) (((full p).blocks a sz i z).out (probe r)) 0 0) := by
  let addr := signalGen a sz (full p).bits
  let add : ScriptAt p U C d (fun n _ _ =>
      Routine.Gen.copies (1*rawWidth p (W n) (a.uniform.time n) ((full p).room a sz n))
      [literal .incA]) :=
    Streaming.Script.cursor (Counter.unary addr 1) [literal .incA]
  refine ((Streaming.Script.fixed [literal .reset]).append add).congr ?_
  intro i v ctx _
  simp only [Assembler.move,copies_single,one_mul,Fin.val_zero,List.replicate_zero,List.append_nil]
  rfl

structure Bodies where
  boot : ScriptAt p U C 2 (fun i v ctx =>
    ins ((full p).steps a sz i v .boot (atReg 1 ctx)))
  pre : ScriptAt p U C 4 (fun i v ctx =>
    ins ((full p).steps a sz i v (.pre (atReg 3 ctx)) (atReg 1 ctx)))
  post : ScriptAt p U C 4 (fun i v ctx =>
    ins ((full p).steps a sz i v (.post (atReg 3 ctx)) (atReg 1 ctx)))
  probe : ScriptAt p U C 2 (fun i v ctx =>
    ins (((full p).blocks a sz i v).read (some (atReg 1 ctx))))
  finalTest : ScriptAt p U C 0 (fun i v _ => ins (((full p).blocks a sz i v).read none))

variable (b : Bodies a sz)

def indexed (b : Bodies a sz) : Routed.IndexedBlocks ((full p).blocks a sz) where
  start := printStart a sz
  boot := b.boot
  pre := b.pre
  test := b.probe
  post := b.post
  tail := b.finalTest
  probeMove := printMove a sz (fun ctx => some (atReg 1 ctx))
  finalMove := printMove a sz (fun _ => none)

def uniform (b : Bodies a sz) : Routed.Printer a ((full p).blocks a sz) :=
  (indexed a sz b).printer a (widthGen a sz (full p).bits)

def schedule (b : Bodies a sz) :=
  Routed.schedule a ((full p).blocks a sz) (uniform a sz b)

theorem printer_ok (i : ℕ) (A : MatrixOracle.Oracle p) (v : PublicData p (U i) (C i)) :
    let g := uniform a sz b
    let pkt := (v,MatrixOracle.registered A v.keys)
    g.print.machine.emits i (serial true pkt) (g.print.time i) ((full p).tape a sz i pkt) ∧
      (schedule a sz b).build i A v = (full p).parseAt a sz i A v := by
  intro g pkt
  refine ⟨g.print.generates i _,?_⟩
  rw [MatrixOracle.Schedule.build_eq]
  rfl

theorem uniform_preservation {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Corresponds a (schedule a sz b) base i) ∧
    (Poly (MatrixOracle.time sz a (schedule a sz b) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (schedule a sz b) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (schedule a sz b) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (schedule a sz b) (amplify a))) :=
  Routed.preservation a _ base sz (uniform a sz b) (full_checked a sz base)

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
