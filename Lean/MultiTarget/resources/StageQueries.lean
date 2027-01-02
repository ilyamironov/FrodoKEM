import StageChecked
import MatFullGame

/-! Exact oracle counts for the parsed staged script. The launch loads
the two tables. Local ticks, probes and their adjoints use no further
queries. The count is for each pass before amplitude amplification. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

open Routed
open private MatrixOracle.Circuit.join_price from MatPhysicalCost

def LocalOnly (xs : List (Op p n)) := ∀ g ∈ xs, ∃ t, g = Op.localGate t

theorem local_cost (xs : List (Op p n)) (localOnly : LocalOnly xs) (v x : ℕ) :
    (block xs).weighted v x 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    obtain ⟨t,rfl⟩ := localOnly g (by simp)
    exact (Nat.zero_add _).trans (ih (fun y hy => localOnly y (List.mem_cons_of_mem _ hy)))

theorem sweep_cost (xs : ℕ → Ops p w) (hl : ∀ i, LocalOnly (xs i)) (d v x : ℕ) :
    (block (sweep xs d)).weighted v x 0 = 0 := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [sweep,MatrixOracle.Circuit.join_price,local_cost _ (hl 0),Nat.zero_add]
    exact ih _ (fun i => hl _)

variable {users work : ℕ → ℕ} (a : Source.Family p users work) (l : ℕ) [NeZero (users l)]
    (cap : ℕ) (k : ℕ) (hk : need a l cap ≤ k) (steps : Steps a l cap k)
    (localOnly : ∀ z b i, LocalOnly (steps z b i)) (z : Packet p (users l) cap)

include localOnly

theorem cell_cost (i d v x : ℕ) :
    (Assembler.cell (segment (pieces a l cap k hk steps z) d i)).cost v x 0 = 0 := by
  have left := sweep_cost (steps z (.pre i)) (localOnly z _) d v x
  have right := sweep_cost (steps z (.post i)) (localOnly z _) d v x
  have test := local_cost _ (tests_local a l cap z (some i) k hk) v x
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add left (congrArg (2*·) test)) right).trans rfl

theorem oracle_cost (t v x : ℕ) :
    ((parse (width a l k) (stream a l cap k hk steps z)).compile t).program.weighted v x 0 =
      MatrixOracle.Circuit.privateReads p * v + MatrixOracle.Circuit.expansionReads p * x := by
  rw [stream,Routed.parsed,Assembly.Script.compile_cost]
  let b := pieces a l cap k hk steps z
  have h : (block (listing b (depth a l) (probes a l)).boot).weighted v x 0 =
      MatrixOracle.Circuit.privateReads p * v + MatrixOracle.Circuit.expansionReads p * x := by
    rw [listing,MatrixOracle.Circuit.join_price]
    exact (congrArg₂ Nat.add (Joint.launch_calls p (Joint.innerWidth p (work l) (a.uniform.time l) k) v x)
      (sweep_cost (steps z .boot) (localOnly z _) (depth a l) v x)).trans (Nat.add_zero _)
  have e : (block (listing b (depth a l) (probes a l)).tail).weighted v x 0 = 0 :=
    local_cost _ (tests_local a l cap z none k hk) v x
  dsimp only [b] at h e
  simp only [Assembler.script,h,e,List.map_map,Function.comp_def,Nat.mul_zero,Nat.add_zero]
  have plain : (fun i : Fin (probes a l) =>
      (Assembler.cell (segment b (depth a l) i.val)).cost v x 0) = fun _ => 0 :=
    funext (fun i => cell_cost a l cap k hk steps localOnly z _ _ _ _)
  simp only [listing,List.map_ofFn,Function.comp_def]
  rw [plain,List.ofFn_const,List.sum_replicate]
  simp

def execute (A : MatrixOracle.Oracle p) :=
  Assembly.emit (parsed a l cap k hk steps A) (probes a l)

theorem queryCount (A : MatrixOracle.Oracle p) (v : PublicData p (users l) cap) (h : Tape p) :
    (Port.fill A v.keys).gates = users l*p.n*rowPrice p ∧
    ((execute a l cap k hk steps A v).program.lower h).queries = MatrixOracle.Circuit.expansionReads p ∧
    (execute a l cap k hk steps A v).program.calls = MatrixOracle.Circuit.privateReads p := by
  let z := (v,MatrixOracle.registered A v.keys)
  refine ⟨(Port.fill_cost A v.keys).1,?_,?_⟩
  · rw [Shared.Circuit.queries,Program.weighted_lower]
    exact (oracle_cost a l cap k hk steps localOnly z (probes a l) 0 1).trans (by simp)
  · rw [Program.weighted_calls]
    exact (oracle_cost a l cap k hk steps localOnly z (probes a l) 1 0).trans (by simp)

end
end Frodo.Security.SeedOnly.UniformGate.Stage
