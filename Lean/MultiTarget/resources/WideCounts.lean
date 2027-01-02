import WideFamily
import WideCost
import BitLegacy

/-! Exact query counts on the translated schedule. This path still
performs the table initialization. Charge it even when the main loop
does no work. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

open MatrixOracle.Detect
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (ins literal)
open Routed (ScriptAt)

open Routed (listing segment sweep)
theorem init_weight (w v x : ℕ) :
    (block (start (launch p w))).weighted v x 0 =
      MatrixOracle.Circuit.privateReads p * v + MatrixOracle.Circuit.expansionReads p * x := by
  have init : IsLocal (setPort p (Routed.Joint.widthLast p w+1)) := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨_,rfl⟩
  rw [start,Placement.cat_calls,Placement.weighted_lift,Stage.local_cost _ init,zero_add]
  exact Routed.Joint.launch_calls p w v x

theorem sweep_weight (b : Routed.Pieces p w) (h : LocalBody b) (t depth v x : ℕ) :
    ((parse (span p (w+1)) (Routed.emit (pieces b) depth t)).compile t).program.weighted v x 0 =
      (block (start b.start)).weighted v x 0 := by
  rw [Routed.parsed,Assembly.Script.compile_cost]
  let B := pieces b
  have hs (a : Pass) : (block (sweep (B.step a) depth)).weighted v x 0 = 0 :=
    Stage.sweep_cost _ (fun j => emit_local _ (h.step a j)) depth v x
  have ht (i) : (block (B.read i)).weighted v x 0 = 0 :=
    Stage.local_cost _ (emit_local _ (h.read i)) v x
  have hh : (block (listing B depth t).boot).weighted v x 0 =
      (block (start b.start)).weighted v x 0 := by
    rw [listing,Placement.cat_calls,hs,Nat.add_zero]
    rfl
  have he : (block (listing B depth t).tail).weighted v x 0 = 0 := ht none
  have plain : (fun i : Fin t =>
      (Assembler.cell (segment B depth i.val)).cost v x 0) = fun _ => 0 := by
    funext i
    exact (congrArg₂ Nat.add (congrArg₂ Nat.add (hs (.pre i.val))
      (congrArg (2*·) (ht (some i.val)))) (hs (.post i.val))).trans rfl
  dsimp only [B] at hh he
  simp only [Assembler.script,hh,he,List.map_map,Function.comp_def,Nat.mul_zero,Nat.add_zero]
  simp only [listing,List.map_ofFn,Function.comp_def]
  rw [plain,List.ofFn_const,List.sum_replicate]
  simp

theorem counts (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) (h : Tape p) :
    let m := Assembly.emit (parseAt a sz i A) (probes a i) v
    (Port.fill A v.keys).gates = U i*p.n*rowPrice p ∧
    (m.program.lower h).queries = 2 * 2^(8*p.seedSEBytes+1) ∧
    m.program.calls = 2 * BitContract.privateCount p := by
  let z := (v,MatrixOracle.registered A v.keys)
  have bill (j k : ℕ) := (sweep_weight _ (body a sz i z) (probes a i) (Routed.depth a i) j k).trans
    (init_weight (p:=p) (innerWidth p (W i) (a.uniform.time i) ((full p).room a sz i)) j k)
  refine ⟨(Port.fill_cost A v.keys).1,?_,?_⟩
  · rw [Shared.Circuit.queries,Program.weighted_lower,← BitContract.shared_count]
    exact (bill 0 1).trans (by simp [MatrixOracle.Circuit.expansionReads])
  · rw [Program.weighted_calls,← BitContract.private_count]
    exact (bill 1 0).trans (by simp [MatrixOracle.Circuit.privateReads])


end
end Frodo.Security.SeedOnly.UniformGate.Wide
