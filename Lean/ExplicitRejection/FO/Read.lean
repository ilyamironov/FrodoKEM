import FO.Model

/-!
# Workspace actions and classical controls

All of these operations act within database rows. Address preservation makes
the oracle pullback a permutation, including when the response varies by row.
-/
noncomputable section
open scoped Classical
namespace FO

variable {M R W X Y : Type}

/-- Inverse permutations also preserve the query address. -/
lemma Probe.fixed_symm (a : Probe X Y W) (y : Y) (w : W) :
    a.addr ((a.act y).symm w) = a.addr w := by
  simpa using (a.fixed y ((a.act y).symm w)).symm

def Probe.pullback (a : Probe X Y W) (f : X → Y) : Equiv.Perm W where
  toFun w := a.act (f (a.addr w)) w
  invFun w := (a.act (f (a.addr w))).symm w
  left_inv w := by simp only [a.fixed, Equiv.symm_apply_apply]
  right_inv w := by simp only [a.fixed_symm, Equiv.apply_symm_apply]

lemma readDB_cut (p : DB M R → Prop) (a : Probe X Y W) (f : DB M R → X → Y)
    (u : St M R W) :
    cut (fun z => p z.1) (readDB a f u) = readDB a f (cut (fun z => p z.1) u) := rfl

variable [Fintype W]

lemma row_cut (p : DB M R → Prop) {A : Vec W → Vec W} (h : Iso A) (u : St M R W) :
    cut (fun z => p z.1) (row A u) = row A (cut (fun z => p z.1) u) := by
  have hz : A 0 = 0 := by simpa using h.1 0 0
  funext ⟨d,w⟩
  by_cases hp : p d
  · simp [row, cut, hp]
  · simp only [row, cut, ite_eq_right hp]
    exact (congrFun hz w).symm

lemma readW_iso (a : Probe X Y W) (f : X → Y) : Iso (readW a f) := by
  refine ⟨fun _ _ => rfl, fun u => ?_⟩
  exact Equiv.sum_comp (a.pullback f) (fun w => (u w)^2)

variable [Fintype M] [DecidableEq M] [Fintype R]

lemma row_iso {A : Vec W → Vec W} (h : Iso A) : Iso (row (M:=M) (R:=R) A) := by
  constructor
  · intro u v
    funext ⟨d,w⟩
    exact congrFun (h.1 (fun i => u (d,i)) (fun i => v (d,i))) w
  · intro u
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun d _ => h.2 (fun w => u (d,w))

lemma readDB_iso (a : Probe X Y W) (f : DB M R → X → Y) : Iso (readDB a f) := by
  refine ⟨fun _ _ => rfl, fun u => ?_⟩
  unfold mass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun d _ => (readW_iso a (f d)).2 (fun w => u (d,w))

lemma blank_mass (u : Vec W) : mass (blank (M:=M) (R:=R) u) = mass u := by
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [blank, ite_pow]
end FO
