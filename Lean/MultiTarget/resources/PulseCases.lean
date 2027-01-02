import PulsePrinter
import PulseOrdinalGen
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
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
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Assembler (ins)
open Routed (ScriptAt)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

abbrev alternatives (i : ℕ) :=
  Fintype.card (Choice p (W i) (U i) (a.uniform.time i))

private def oneBranch (z : Packet p u c) [NeZero u] (ops : List (Source.Opcode p))
    (A : Pass) (tick : ℕ) (key : Choice p w u q) (le : ops.length ≤ q)
    (hk : allowance p w u c q ≤ k) (lib : Bank z w q k r) :
    List (Local (Header p) (lastWire p w q k+1)) :=
  guarded (n:=rawWidth p w q k) (mask z ops A tick key le hk) (words z lib key)

def branch (i : ℕ) (v : Packet p (U i) (C i)) (A : Pass) (tick j : ℕ) :
    List (Local (Header p) ((full p).wires a sz i+1)) :=
  let key := if h : j < alternatives a i then
      ordinal p (W i) (U i) (a.uniform.time i) ⟨j,h⟩
    else none
  oneBranch (w:=W i) (q:=a.uniform.time i) (k:=(full p).room a sz i)
    v (Source.Adaptive.Readout.output a i v.1.keys) A tick key
    (output_le a i v.1.keys) ((full p).enough a sz i) ((full p).gatesAt a sz i v)

def portion (i : ℕ) (v : Packet p (U i) (C i)) (A : Pass) (t : ℕ) (j : Fin (alternatives a i)) :=
  ins ((branch a sz i v A t j.val).map Op.localGate)

theorem pieces_eq (i : ℕ) (v : Packet p (U i) (C i)) (A : Pass) (t : ℕ) :
    ins ((full p).steps a sz i v A t) =
      (List.ofFn (portion a sz i v A t)).flatten := by
  unfold Backend.steps compile step
  rw [serialize]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [portion,branch,oneBranch,dite_eq_left j.isLt]

def partAt (A : List ℕ → Pass) (i : ℕ) (v : Packet p (U i) (C i)) (ctx : List ℕ) :=
  branch a sz i v (A (ctx.drop 2)) (atReg 3 ctx) (atReg 1 ctx)

def emitStep {d : ℕ} (A : List ℕ → Pass)
    (part : ScriptAt p U C (d+2) (fun i v ctx =>
      ins ((partAt a sz A i v ctx).map Op.localGate))) :
    ScriptAt p U C d (fun i v ctx => ins ((full p).steps a sz i v (A ctx) (atReg 1 ctx))) :=
  (indexedLoop (ordinalGen a sz)
    (fun i v ctx => portion a sz i v (A ctx) (atReg 1 ctx)) _ part
    (fun _ _ _ _ _ => rfl)).congr (fun i v _ _ => (pieces_eq a sz i v _ _).symm)

def readAt (probe : List ℕ → Option ℕ)
    (i : ℕ) (v : Packet p (U i) (C i)) (ctx : List ℕ) :=
  locals (((full p).blocks a sz i v).read (probe ctx))

theorem readAt_eq (probe : List ℕ → Option ℕ) (i : ℕ) (v : Packet p (U i) (C i)) (ctx : List ℕ) :
    (readAt a sz probe i v ctx).map Op.localGate = ((full p).blocks a sz i v).read (probe ctx) :=
  locals_ok _ (Stage.tests_local a i (C i) v _ _ ((full p).fits a sz i))

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
