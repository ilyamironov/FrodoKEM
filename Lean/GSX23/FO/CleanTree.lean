import FO.TreeCompile
import FO.Duration

/-!
# Clean scratch space under adaptive control

When each expanded gate restores its scratch space, measuring the original
registers commutes with adjoining that space. Induction applies to the two
unnormalized outcomes separately and preserves both query counts and time.
-/
noncomputable section
open scoped Classical
namespace FO.Poly
variable {T U J W I : Type}

def fresh [DecidableEq J] (j0 : J) (u : Vec I) : Vec (J × I) :=
  fun z => if z.1 = j0 then u z.2 else 0

lemma fresh_mass [DecidableEq J] [Fintype J] [Fintype I] (j0 : J) (u : Vec I) :
    mass (fresh j0 u) = mass u := by
  unfold mass
  rw [Fintype.sum_prod_type_right]
  simp [fresh, ite_pow]

lemma cut_fresh [DecidableEq J] (j0 : J) (p : I → Prop) (u : Vec I) :
    cut (fun z => p z.2) (fresh j0 u) = fresh j0 (cut p u) := by
  funext ⟨j,i⟩
  by_cases hi : p i <;> simp [cut, fresh, hi]

private lemma eval_list [Fintype I] (ts : List T) (s : Tree T W) (L : T → Vec I → Vec I)
    (obs : I → W) (win : W → Prop) (u : Vec I) :
    (ts.foldr Tree.step s).eval L obs win u = s.eval L obs win (execute ts L u) := by
  induction ts generalizing u with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem eval_clean [DecidableEq J] [Fintype J] [Fintype I] (j0 : J) (emit : T → List U)
    (run : U → Vec (J × I) → Vec (J × I)) (gate : T → Vec I → Vec I)
    (obs : I → W) (win : W → Prop)
    (ok : ∀ t u, execute (emit t) run (fresh j0 u) = fresh j0 (gate t u))
    (s : Tree T W) (u : Vec I) :
    (s.bindGates emit).eval run (fun z => obs z.2) win (fresh j0 u) = s.eval gate obs win u := by
  induction s generalizing u with
  | stop =>
    simp only [Tree.bindGates, Tree.eval, Function.comp_def]
    rw [cut_fresh j0 (fun i => win (obs i)), fresh_mass]
  | step t s ih =>
    rw [Tree.bindGates, eval_list, ok, Tree.eval, ih]
  | branch p a b ha hb =>
    simp only [Tree.bindGates, Tree.eval, Function.comp_def]
    rw [cut_fresh j0 (fun i => p (obs i)),
      cut_fresh j0 (fun i => ¬p (obs i)), ha, hb]

theorem eval_relabel [Fintype I] (f : T → U) (gate : U → Vec I → Vec I)
    (s : Tree T W) (obs : I → W) (win : W → Prop) (u : Vec I) :
    s.eval (gate ∘ f) obs win u = (relabel f s).eval gate obs win u := by
  induction s generalizing u with
  | stop => rfl
  | step t s ih => exact ih (gate (f t) u)
  | branch p a b ha hb => exact congrArg₂ (· + ·) (ha _) (hb _)

theorem duration_expand (L : T → List U) (w : U → ℕ) (s : Tree T W) :
    duration w (s.bindGates L) = duration (fun t => ((L t).map w).sum) s := by
  induction s with
  | stop => rfl
  | step t s ih => rw [Tree.bindGates, duration_prefix, ih, duration]
  | branch p a b ha hb => rw [Tree.bindGates, duration, duration, ha, hb]

private lemma cost_list (ts : List T) (s : Tree T W) (active : T → Bool) :
    (ts.foldr Tree.step s).cost active = ts.countP active + s.cost active := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldr_cons, Tree.cost, ih, List.countP_cons]
    omega

theorem cost_expand (L : T → List U) (active : U → Bool) (orig : T → Bool)
    (h : ∀ t, (L t).countP active = if orig t then 1 else 0) (s : Tree T W) :
    (s.bindGates L).cost active = s.cost orig := by
  induction s with
  | stop => rfl
  | step t s ih => rw [Tree.bindGates, cost_list, h, ih, Tree.cost]
  | branch p a b ha hb => rw [Tree.bindGates, Tree.cost, Tree.cost, ha, hb]

end FO.Poly
