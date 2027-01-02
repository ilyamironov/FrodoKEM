import MatHeaderStep

/-! Serial equality tests on a bank of spill bits. The scratch wire
at one position supplies the control of the next position. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

variable [DecidableEq H]
def ladder (H : Type) : {a : ℕ} → (Fin a → Fin n) → (Fin a → Fin n) →
    Fin n → Fin n → Word a → List (Atom H n)
  | 0, _, _, e, t, _ => [.cx e t]
  | _m+1, f, g, e, t, y =>
    check H e (f 0) (g 0) (y 0) ++
    ladder H (f ∘ Fin.succ) (g ∘ Fin.succ) (g 0) t (y ∘ Fin.succ) ++
    check H e (f 0) (g 0) (y 0)

structure Apart (f g : Fin a → Fin n) (e t : Fin n) : Prop where
  et : e ≠ t
  ef : ∀ j, e ≠ f j
  eg : ∀ j, e ≠ g j
  tf : ∀ j, t ≠ f j
  tg : ∀ j, t ≠ g j
  fg : ∀ j l, f j ≠ g l
  gi : Function.Injective g

theorem Apart.tail {f g : Fin (a+1) → Fin n} {e t : Fin n} (d : Apart f g e t) :
    Apart (f ∘ Fin.succ) (g ∘ Fin.succ) (g 0) t :=
  ⟨(d.tg _).symm,fun _ => (d.fg _ _).symm,fun j h => (Fin.succ_ne_zero j) (d.gi h.symm),
    fun _ => d.tf _,fun _ => d.tg _,fun _ _ => d.fg _ _,d.gi.comp (Fin.succ_injective _)⟩

theorem check_size (H : Type) (e i t : Fin n) (b : Bool) : (check H e i t b).length ≤ 2 := by
  cases b <;> simp [check]

theorem ladder_size (H : Type) (f g : Fin a → Fin n) (e t : Fin n) (y : Word a) :
    (ladder H f g e t y).length ≤ 4*a+1 := by
  induction a generalizing e with
  | zero => simp [ladder]
  | succ a ih =>
    rw [ladder,List.length_append,List.length_append]
    have h := check_size H e (f 0) (g 0) (y 0)
    have step := ih (f ∘ Fin.succ) (g ∘ Fin.succ) (g 0) (y ∘ Fin.succ)
    omega

private theorem dec_cons (b x : Word (a+1)) :
    decide (b=x) = (decide (b 0 = x 0) && decide (b ∘ Fin.succ = x ∘ Fin.succ)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨e,h⟩
    funext j
    exact Fin.cases e (fun k => congrFun h k) j

private theorem erase (x : Word n) {e i k t : Fin n} (b v w : Bool)
    (h : e ≠ t) (a : e ≠ k) (d : i ≠ k) (g : i ≠ t) (q : t ≠ k)
    (defn : v = (x e && decide (x i = b))) :
    let x' := put (put x k v) t w
    put x' k (x' e && decide (x' i = b)) = put x t w := by
  dsimp only
  rw [other _ _ h,other _ _ a,other _ _ g,other _ _ d,←defn,commute _ q,put_put]
  simp

theorem ladder_run (u : H) (x : Word n) (f g : Fin a → Fin n)
    (e t : Fin n) (y : Word a) (d : Apart f g e t) (clean : ∀ j, x (g j) = false) :
    Runs (ladder H f g e t y) (u,x) (u,put x t (x e && decide (x ∘ f = y))) := by
  induction a generalizing e x with
  | zero =>
    have h : x ∘ f = y := Subsingleton.elim _ _
    rw [h, decide_eq_true (rfl : y = y),Bool.and_true]
    exact cx u x d.et
  | succ a ih =>
    let b := x e && decide (x (f 0) = y 0)
    let z := put x (g 0) b
    have h0 : z (g 0) = b := by simp [z,clean]
    have hz : z ∘ (f ∘ Fin.succ) = (x ∘ f) ∘ Fin.succ := by
      funext j
      exact other _ _ (d.fg _ _)
    have hc (j : Fin a) : z (g j.succ) = false :=
      (other _ _ (show g j.succ ≠ g 0 from fun h => Fin.succ_ne_zero _ (d.gi h))).trans (clean _)
    have start := check_run u x (y 0) (d.eg 0) (d.fg 0 0) (d.ef 0)
    have step := ih z _ _ _ (y ∘ Fin.succ) d.tail hc
    let w := x e && decide (x ∘ f = y)
    have value : (z (g 0) && decide (z ∘ (f ∘ Fin.succ) = y ∘ Fin.succ)) = w := by
      unfold w
      rw [h0,hz,dec_cons (x ∘ f),←Bool.and_assoc]
      rfl
    rw [value] at step
    have finish := check_run u (put z t w) (y 0) (d.eg 0) (d.fg 0 0) (d.ef 0)
    have off := erase x (y 0) b w d.et (d.eg 0) (d.fg 0 0) (d.tf 0).symm (d.tg 0) rfl
    dsimp only at off
    change put (put z t w) _ _ = _ at off
    rw [off] at finish
    exact (start.join step).join finish

def matchFrame (f g : Fin a → Fin n) (e t : Fin n) (v : H × Word a) :=
  [.read v.1 e] ++ ladder H f g e t v.2 ++ [.read v.1 e]

theorem match_size (f g : Fin a → Fin n) (e t : Fin n) (v : H × Word a) :
    (matchFrame f g e t v).length ≤ 4*a+3 := by
  rw [matchFrame,List.length_append,List.length_append,List.length_singleton]
  have := ladder_size H f g e t v.2
  omega

theorem match_run (u : H) (x : Word n) (f g : Fin a → Fin n)
    (e t : Fin n) (v : H × Word a) (d : Apart f g e t)
    (hc : x e = false) (clean : ∀ j, x (g j) = false) :
    Runs (matchFrame f g e t v) (u,x) (u,put x t (decide ((u,x ∘ f) = v))) := by
  let z := put x e (decide (u = v.1))
  have step := ladder_run u z _ _ _ _ v.2 d (fun j =>
    (other _ _ (d.eg j).symm).trans (clean j))
  have en : z e = decide (u = v.1) := by simp [z,hc]
  have src : z ∘ f = x ∘ f := funext (fun j => other _ _ (d.ef j).symm)
  have eq : (z e && decide (z ∘ f = v.2)) = decide ((u,x ∘ f) = v) := by
    rw [en,src]
    apply Bool.eq_iff_iff.mpr
    simp [Prod.ext_iff]
  rw [eq] at step
  have h := ((read u v.1 x e).join step).join (read u v.1 _ e)
  unfold z at h
  rw [commute _ d.et.symm,put_put] at h
  simp only [Bool.xor_self, put_off] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
