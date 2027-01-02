import MatLoad
import MatCarry

/-! One script for all tape completions. The controller bank is a
direct sum of fixed blocks. Its index is the register populated by the
oracle instructions in the boot stage. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins Assembly RewindAmplify QuantumChallengeCell
namespace Loader
variable {I J M K : Type} [Fintype I] [Fintype K] {wt : I → ℕ} {B q : ℕ}

def control (V : Mem p → Unitary K) : PrivateCoins.Program p (Mem p × K) :=
  .block (.fixed (act V))

def cell (V : Mem p → OpCell K) : Cell p (Mem p × K) where
  before := control (fun d => (V d).before)
  test := control (fun d => (V d).test)
  ready := testSet (fun d => (V d).ready)
  oracle := control (fun d => (V d).oracle)

def script (k : K) (V : Mem p → LocalPlan K q) : Script p (Mem p × K) where
  initial := (init p,k)
  boot := .seq (load p K) (control (fun d => (V d).boot))
  cells := List.ofFn (fun i => cell (fun d => (V d).cells i))
  decide := control (fun d => (V d).decide)
  event := testSet (fun d => (V d).event)

theorem cell_ok (h : Tape p) (T : Table p) (m : J → M) (e : Layout wt B K)
    (V : Mem p → OpCell K) (x : Probe I J M)
    (ok : Lines e m x (V (loaded h T))) :
    BasisMatches (taggedLayout (loaded h T) e) h T m x (cell V) :=
  ⟨carry_gate _ e _ (fun d => (V d).before) ok.1,
   carry_gate _ e _ (fun d => (V d).oracle) ok.2.1,
   carry_test _ e _ (fun d => (V d).test) (fun d => (V d).ready) ok.2.2⟩

theorem boot_ok (h : Tape p) (T : Table p) (k : K) (V : Mem p → LocalPlan K q) :
    prepared (Assembly.gate h T (script k V).boot) (script k V).initial =
      inject (loaded h T) (prepared (V (loaded h T)).boot k) := by
  let U := fun d => (V d).boot
  refine (congrArg (act U) (load_ok h T k)).trans ?_
  have eq (d : Mem p) : vector (d,k) = inject d (vector k) := (inject_single d k).symm
  rw [eq,act_inject]
  rfl

theorem script_ok (h : Tape p) (T : Table p) (m : J → M) (e : Layout wt B K)
    (P : Public.Plan I J M) (k : K) (V : Mem p → LocalPlan K q)
    (ok : LocalParts e m P k (V (loaded h T))) :
    BasisParts (taggedLayout (loaded h T) e) h T m P (script k V) := by
  constructor
  · rw [boot_ok,ok.start,inject_pack]
  · refine by_index (Y:=Cell p (Mem p × K)) (f:=(V (loaded h T)).cells) ok.probes
      (fun i => cell (fun d => (V d).cells i))
      (BasisMatches (taggedLayout (loaded h T) e) h T m) ?_
    intro i x hx
    exact cell_ok h T m e (fun d => (V d).cells i) x hx
  · exact carry_test _ e _ (fun d => (V d).decide) (fun d => (V d).event) ok.decision

end Loader
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
