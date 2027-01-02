import PrepController
import UniformTranslateDecode

/-! Compute the actual public plan for a sequence of source work gates.
There may be a nonzero probe budget. Every unused probe contributes a
separate, unmarked identity step. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open QuantumChallengeCell
open private Branch.large Branch.large_put from BranchLower
variable {I J M Y H X R Z : Type} [Fintype I] [Fintype Y] [Fintype M]
    [Nonempty M] {msg : H → J → M} {q d : ℕ}

def sequence (e : Finset I) : List (Unitary I) → Branch.Tree I J M Y H msg
  | [] => .done e
  | U :: us => .gate U (sequence e us)

def applyAll (v : State I) : List (Unitary I) → State I
  | [] => v
  | U :: us => applyAll (U v) us

local notation "Seq" => Branch.Tree I J M Y H msg
local notation "Line" => Control.Line (M × I) J M H msg d
section
attribute [local instance 2000] Classical.typeDecidableEq

theorem sequence_build (e : Finset I) (us : List (Unitary I))
    (fit : (sequence e us : Seq).Fits 0 q d) (v : State I)
    (m : M) (z : Y ⊕ M) :
    let t := (sequence e us : Seq)
    let s := Control.build z (t.lower m) 0 q d (t.lower_fits m fit)
    s.first (Branch.put m v) = Branch.put m (applyAll v us) ∧
    (∀ i, (s.body i).probe = (Control.Line.id : Line).probe) ∧
    s.event = ({m} ×ˢ e : Finset (M × I)) := by
  induction us generalizing v with
  | nil =>
    simp only [sequence,Branch.Tree.lower,Control.build,Control.Script.finish,applyAll]
    exact ⟨rfl,fun _ => rfl,rfl⟩
  | cons U us ih =>
    rw [sequence] at fit
    have r := ih fit (U v)
    simp only [sequence,Branch.Tree.lower,Control.build,Control.Script.applyGate,
      applyAll]
    exact ⟨(congrArg _ (Branch.large_put U m v)).trans r.1,r.2⟩

theorem sequence_plan (e : Finset I) (us : List (Unitary I))
    (fit : (sequence e us : Seq).Fits 0 q d) (v : State I) (unit : ‖v‖=1) :
    let P := (Branch.compile (sequence e us : Seq) fit v unit).plan
    let m := Classical.arbitrary M
    P.input = Branch.put m (applyAll v us) ∧
    P.probes = List.ofFn (fun _ : Fin q => (Control.Line.id : Line).probe) ∧
    P.event = ({m} ×ˢ e : Finset (M × I)) := by
  intro P m
  obtain ⟨first,body,event⟩ := sequence_build e us fit v m (Sum.inr (Classical.arbitrary M) : Y ⊕ M)
  refine ⟨(Prep.branch_input _ _ _ _).trans first,?_,event⟩
  exact congrArg List.ofFn (funext body)

end

variable [Fintype Z] [Fintype X] [Fintype R] [Nonempty R]

theorem work_empty (U : Unitary Z) (v : State Z) :
    Ports.work U (emptyInit (X:=X) (Y:=R) v) = emptyInit (U v) := by
  ext ⟨z,b⟩
  let s : State Z := WithLp.toLp 2 fun i => emptyInit v (i,b)
  change U s z = emptyInit (U v) (z,b)
  by_cases h : b = fun _ => none
  · have hs : s = v := by ext i; simp [s,emptyInit,h]
    rw [hs]
    simp [emptyInit,h]
  · have hs : s = 0 := by ext i; simp [s,emptyInit,h]
    rw [hs,map_zero]
    simp [emptyInit,h]

theorem work_sequence (xs : List (Translate.Command w)) (T : Table p) (v : State (Wires p w)) :
    applyAll (emptyInit (X:=X) (Y:=R) v)
      (xs.map (fun x => Ports.work (Translate.meaning T x))) =
        emptyInit (Translate.eval T xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons cmd xs ih =>
    erw [List.map_cons,applyAll,work_empty,ih]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Physical
