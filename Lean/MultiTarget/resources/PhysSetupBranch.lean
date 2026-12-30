import PhysSetupDecision

/-! Plain semantics of the adaptive decision experiment. -/
namespace Frodo.Security.SeedOnly.Assembly.Decision
open QuantumPuncture QuantumPuncture.Rewind QuantumPuncture.Rewind.Branch
open private Branch.switch Branch.large Branch.large_put Branch.lift_cut Branch.switch_put
  Branch.request Branch.read_cut from BranchLower
open private Branch.inhabited_of_unit from ControlBranch
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
variable {I J M H Y : Type} [Fintype I] [Fintype Y] [Fintype M] {msg : H → J → M} {n q k : ℕ}

def value : Branch.Tree I J M Y H msg → State I → ℝ
  | .done E, ψ => QROM.acceptMass E ψ
  | .gate U t, ψ => value t (U ψ)
  | .split f t, ψ => ∑ y, value (t y) (Control.cut f y ψ)
  | .probe q _ _ t, ψ => value t (q.reference (q.prepare ψ))
  | .ask _ ref _ _ t, ψ => value (t ref) ψ

private theorem emptyScore (t : Control.Tree I J M Y H msg) : forwardTree t 0 = 0 := by
  induction t with
  | done => simp [forwardTree,QROM.acceptMass]
  | gate _ _ ih | probe _ _ _ _ ih => simp [forwardTree,ih]
  | split f t ih =>
    have e (y : Y) : Control.cut f y 0 = 0 := by ext; simp [Control.cut]
    simp [forwardTree,e,ih]

theorem lowerScore (t : Branch.Tree I J M Y H msg) (a : M) (ψ : State I) :
    forwardTree (t.lower a) (put a ψ) = value t ψ := by
  induction t generalizing ψ with
  | done E =>
    simp [Tree.lower,forwardTree,value,QROM.acceptMass,put]
  | gate U t ih =>
    rw [Tree.lower,forwardTree,value,Branch.large_put,ih]
  | probe p V same t ih =>
    rw [Tree.lower,forwardTree,value]
    change forwardTree (t.lower a) (Branch.large M p.reference (Branch.large M p.prepare (put a ψ))) = _
    rw [Branch.large_put,Branch.large_put,ih]
  | split f t ih =>
    simp only [Tree.lower,forwardTree,Fintype.sum_sum_type,value,Branch.lift_cut,ih]
    simp [QROM.acceptMass]
  | ask cand ref key same t ih =>
    rw [Tree.lower,forwardTree,value]
    have prep : (Branch.request I cand a ref).prepare (put a ψ) = put a ψ := rfl
    change forwardTree _ (Branch.switch I a ref ((Branch.request I cand a ref).prepare (put a ψ))) = _
    simp only [prep,Branch.switch_put,forwardTree,Fintype.sum_sum_type,Branch.read_cut (Y:=Y)]
    simp only [QROM.acceptMass,Finset.sum_empty,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single ref]
    · rw [ite_eq_left rfl,Branch.switch_put,ih]
    · intro b _ ne
      rw [ite_eq_right ne,map_zero,emptyScore]
    · simp

theorem compileScore [Nonempty M] (t : Branch.Tree I J M Y H msg)
    (fit : t.Fits n q k) (ψ : State I) (unit : ‖ψ‖ = 1) :
    measurePlan (Branch.compile t fit ψ unit).plan = value t ψ := by
  let _ : Nonempty I := Branch.inhabited_of_unit ψ unit
  unfold Branch.compile
  rw [controlScore,lowerScore]

end
end Frodo.Security.SeedOnly.Assembly.Decision
