import ReaderObsLet

/-! Rotate live registers. This also implements weakening by one or more
leading registers without changing the meaning of any older index. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
variable {α γ : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f : ∀ n, X n → List ℕ → ℕ} {g : ∀ n, X n → List ℕ → γ}

namespace Box

def unpark (d : ℕ) : Box α Unit :=
  (duplicate d).bind fun _ => loop (dropStep (d+1)) ()

def unparkCost (M : ℕ) := duplicateCost M + (M+1)*regCost M

theorem unpark_ok (a : Tape) (p : List Bits) (r : Bits) (k M : ℕ)
    (le : (bank p).length + p.length + r.length + 3*k+2 ≤ M) :
    (unpark p.length (α:=α)).OK a (home p (pack (marks k) ++ r)) ()
      a (frame [] (marks k) (bank p ++ r)) [] (unparkCost M) := by
  have dup := duplicate_ok (α:=α) a p r k M (by omega)
  have drop := dropStep_ok (α:=α) a (marks k::p) r k M
    (by simp only [bank_cons,List.length_append,List.length_cons,plen,marks_len];omega)
  rw [duo_eq,duo_tail] at drop
  exact first dup (drop.weaken (Nat.mul_le_mul_right _ (show k+1 ≤ M+1 by omega)))

end Box

def rotateSize (R d t : ℕ) := 3*(R+d+t+2)

def rotateCost (M t : ℕ) := slideCost M + (t + (unparkCost M + (slideCost M+1))) + M

theorem rotate_poly {R t : ℕ → ℕ} (h : Poly R) (d : ℕ) (v : Poly t) :
    Poly fun n => rotateCost (rotateSize (R n) d (t n)) (t n) := by
  have M := (Poly.const 3).mul (((h.add (Poly.const d)).add v).add (Poly.const 2))
  have e := M.add (Poly.const 1)
  have c := (Poly.const 100).mul e
  have r := e.mul ((Poly.const 2000).mul e)
  have s := c.add r
  have u := (c.add ((Poly.const 2).mul r)).add r
  exact (s.add (v.add (u.add (s.add (Poly.const 1))))).add M

def rotated (r : List ℕ) := r.tail ++ [atReg 0 r]

theorem rotate_store (k : ℕ) (ctx : List ℕ) (r : Bits) :
    store (rotated (k::ctx)) r = store ctx (pack (marks k) ++ r) := by
  change store (ctx ++ [k]) r = _
  rw [store_append,store_cons,store_nil]

def Counter.rotate (b : Counter input (d+1) f) :
    Counter input (d+1) (fun n x ctx => f n x (rotated ctx)) where
  program := (slide d).bind fun _ => b.program.bind fun _ =>
    (unpark (d+1)).bind fun _ => slide 1
  time n R := rotateCost (rotateSize R d (b.time n R)) (b.time n R)
  poly h := rotate_poly h d (b.poly h)
  correct := by
    intro α n x ctx r R e h
    cases ctx with
    | nil => simp at e
    | cons k ctx =>
      have ec := Nat.succ.inj e
      let a := Routine.home n (input n x)
      let t := b.time n R
      let M := rotateSize R d t
      let p := regs ctx
      let v := f n x (rotated (k::ctx))
      have hp : p.length = d := by simp [p,regs,ec]
      have le : 2*k+1+((bank p).length+r.length) ≤ R := by
        rw [store_cons,List.length_append,plen,marks_len] at h
        simpa only [store,List.length_append,p] using h
      have len : (store (rotated (k::ctx)) r).length ≤ R := by
        rw [rotate_store]
        simp only [store,List.length_append,plen,marks_len]
        unfold p at le
        omega
      obtain ⟨hv,body⟩ := b.correct (α:=α) n x (rotated (k::ctx)) r R (by simp [rotated,ec]) len
      rw [rotate_store] at body
      have val : v ≤ t := hv
      have begin₀ := slide_ok (α:=α) a p r k M (by unfold M rotateSize;omega)
      rw [hp] at begin₀
      have back := unpark_ok (α:=α) a (marks v::p) r k M (by
        simp only [bank_cons,List.length_append,plen,marks_len,List.length_cons,M,rotateSize]
        omega)
      rw [duo_tail,List.length_cons,hp] at back
      have swap := slide_ok (α:=α) a [marks v] (bank p ++ r) k M (by
        simp only [bank_cons,List.length_append,plen,marks_len,List.length_cons,
          show bank [] = [] from rfl,List.length_nil,M,rotateSize]
        omega)
      rw [duo_tail] at swap
      simp only [bank_cons,show bank [] = [] from rfl,List.append_nil,List.nil_append,
        List.append_assoc] at back swap
      rw [store_cons]
      refine ⟨(show v ≤ M by unfold M rotateSize;omega).trans (Nat.le_add_left _ _),?_⟩
      exact (first begin₀ (first body (first back (swap.weaken (Nat.le_add_right _ 1))))).weaken
        (Nat.le_add_right _ _)

def Read.rotate [Fintype γ] (b : Read input (d+1) g) :
    Read input (d+1) (fun n x ctx => g n x (rotated ctx)) where
  program := (slide d).bind fun _ => b.program.bind fun z =>
    (unpark d).bind fun _ => done z
  time n R := rotateCost (rotateSize R d (b.time n R)) (b.time n R)
  poly h := rotate_poly h d (b.poly h)
  correct := by
    intro α n x ctx r R e h
    cases ctx with
    | nil => simp at e
    | cons k ctx =>
      have ec := Nat.succ.inj e
      let a := Routine.home n (input n x)
      let M := rotateSize R d (b.time n R)
      let p := regs ctx
      have hp : p.length = d := by simp [p,regs,ec]
      have le : 2*k+1+((bank p).length+r.length) ≤ R := by
        rw [store_cons,List.length_append,plen,marks_len] at h
        simpa only [store,List.length_append,p] using h
      have len : (store (rotated (k::ctx)) r).length ≤ R := by
        rw [rotate_store]
        simp only [store,List.length_append,plen,marks_len]
        unfold p at le
        omega
      have body := b.correct (α:=α) n x (rotated (k::ctx)) r R (by simp [rotated,ec]) len
      rw [rotate_store] at body
      have begin₀ := slide_ok (α:=α) a p r k M (by unfold M rotateSize;omega)
      have back := unpark_ok (α:=α) a p r k M (by unfold M rotateSize;omega)
      rw [hp] at begin₀ back
      rw [store_cons]
      exact (first begin₀ (first body (first back
        ((done_ok (g n x (rotated (k::ctx))) _ _).weaken (Nat.le_add_left _ (slideCost M)))))).weaken (Nat.le_add_right _ _)

theorem rotate_take (ctx : List ℕ) (e : ctx.length = d+1) :
    (rotated ctx).take d = ctx.tail := by
  cases ctx with
  | nil => simp at e
  | cons k ctx =>
    have eq := Nat.succ.inj e
    subst d
    simp [rotated]

def Counter.weakenBy (b : Counter input d f) :
    (m : ℕ) → Counter input (d+m) (fun n x ctx => f n x (ctx.drop m))
  | 0 => b
  | m+1 => (((b.weakenBy m).extend 1).rotate).congr (by
      intro n x ctx e
      rw [rotate_take ctx e]
      cases ctx <;> simp)

def Read.weakenBy [Fintype γ] (b : Read input d g) :
    (m : ℕ) → Read input (d+m) (fun n x ctx => g n x (ctx.drop m))
  | 0 => b
  | m+1 => (((b.weakenBy m).extend 1).rotate).congr (by
      intro n x ctx e
      rw [rotate_take ctx e]
      cases ctx <;> simp)

def Counter.weaken (b : Counter input d f) :
    Counter input (d+1) (fun n x ctx => f n x ctx.tail) :=
  (b.weakenBy 1).congr (by intros n x ctx _;cases ctx <;>rfl)

def Read.weaken [Fintype γ] (b : Read input d g) :
    Read input (d+1) (fun n x ctx => g n x ctx.tail) :=
  (b.weakenBy 1).congr (by intros n x ctx _;cases ctx <;>rfl)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
