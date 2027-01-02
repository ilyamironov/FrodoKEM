import RouteRefines
import MatFullGame

/-! Exact oracle charges for both sweeps of the measured script. The
work gates can be very numerous, even when these two counts are fixed. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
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
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

open private MatrixOracle.Circuit.join_price MatrixOracle.Circuit.free from MatPhysicalCost

theorem localSweep (xs : ℕ → List (Local (Header p) (w+1))) (r v x : ℕ) :
    (block (sweep (fun i => (xs i).map Op.localGate) r)).weighted v x 0 = 0 := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    rw [sweep,MatrixOracle.Circuit.join_price,ih (fun i => xs (i+1)),Nat.add_zero]
    exact MatrixOracle.Circuit.free (fun z => z) (xs 0) _ _

variable {all : Packet p u c → Batch p u c w q} (b : Compiled all) (z : Packet p u c)

theorem noCellCalls (i d v x : ℕ) :
    (Assembler.cell (segment (b.output z) d i)).cost v x 0 = 0 := by
  have left := localSweep (b.gates z (.pre i)) d v x
  have right := localSweep (b.gates z (.post i)) d v x
  have test := check_calls (readTable (all z) z.1.candidate b.room (some i)) v x
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add left (congrArg (2*·) test)) right).trans rfl

theorem oracleCost (t d r v x : ℕ) :
    ((parse (lastWire p w q b.room) (Routed.emit (b.output z) d r)).compile t).program.weighted v x 0 =
      MatrixOracle.Circuit.privateReads p * v + MatrixOracle.Circuit.expansionReads p * x := by
  rw [Routed.parsed,Assembly.Script.compile_cost]
  have h (d : ℕ) :
      (block (listing (b.output z) d r).boot).weighted v x 0 =
        MatrixOracle.Circuit.privateReads p * v + MatrixOracle.Circuit.expansionReads p * x := by
    rw [listing,MatrixOracle.Circuit.join_price]
    exact (congrArg₂ Nat.add (launch_calls p (innerWidth p w q b.room) v x)
      (localSweep (b.gates z .boot) d v x)).trans (Nat.add_zero _)
  have e : (block (listing (b.output z) d r).tail).weighted v x 0 = 0 :=
    check_calls _ _ _
  simp only [Assembler.script,h,e,List.map_map,Function.comp_def,Nat.mul_zero,Nat.add_zero]
  have plain : (fun i : Fin r => (Assembler.cell (segment (b.output z) d i.val)).cost v x 0)
      = fun _ => 0 := funext (fun i => noCellCalls b z _ _ _ _)
  simp only [listing,List.map_ofFn,Function.comp_def]
  rw [plain,List.ofFn_const,List.sum_replicate]
  simp

def execute (A : Oracle p) := Assembly.emit (parsed a n cap A) (probes a n)

theorem queryCount (A : Oracle p) (v : PublicData p (users n) cap) (h : Tape p) :
    (Port.fill A v.keys).gates = users n*p.n*rowPrice p ∧
    ((execute a n cap A v).program.lower h).queries = MatrixOracle.Circuit.expansionReads p ∧
    (execute a n cap A v).program.calls = MatrixOracle.Circuit.privateReads p := by
  let z := (v,MatrixOracle.registered A v.keys)
  refine ⟨(Port.fill_cost A v.keys).1,?_,?_⟩
  · rw [Shared.Circuit.queries,Program.weighted_lower]
    exact (oracleCost (compile a n cap) z (probes a n) (depth a n) (probes a n) 0 1).trans (by simp)
  · rw [Program.weighted_calls]
    exact (oracleCost (compile a n cap) z (probes a n) (depth a n) (probes a n) 1 0).trans (by simp)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
