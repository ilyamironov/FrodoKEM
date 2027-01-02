import ReaderObsArithmetic

/-! A computed register can be bound at the front of the current
context, then removed underneath a returned value. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f g : ∀ n, X n → List ℕ → ℕ} {h : ∀ n, X n → List ℕ → γ}

namespace Counter

def bindCost (t u M : ℕ) := t + (u + ((M+1)*regCost M + 1)) + u

theorem bind_poly {t u R : ℕ → ℕ} (ht : Poly t) (hu : Poly u) (h : Poly R) :
    Poly fun n => bindCost (t n) (u n) (R n + 2*t n + 2*u n + 2) := by
  have e := ((((h.add ((Poly.const 2).mul ht)).add ((Poly.const 2).mul hu)).add
    (Poly.const 2)).add (Poly.const 1))
  exact (ht.add (hu.add ((e.mul ((Poly.const 2000).mul e)).add (Poly.const 1)))).add hu

def bindCounter (a : Counter input d f) (b : Counter input (d+1) g) :
    Counter input d (fun n x ctx => g n x (f n x ctx :: ctx)) where
  program := a.program.bind fun _ => b.program.bind fun _ => loop (dropStep 1) ()
  time n R :=
    let t := a.time n R
    let u := b.time n (R+2*t+1)
    bindCost t u (R+2*t+2*u+2)
  poly h := by
    have t := a.poly h
    exact bind_poly t (b.poly ((h.add ((Poly.const 2).mul t)).add (Poly.const 1))) h
  correct := by
    intro α n x ctx r R e h
    let t := a.time n R
    let u := b.time n (R+2*t+1)
    let M := R+2*t+2*u+2
    let k := f n x ctx
    let v := g n x (k::ctx)
    obtain ⟨le,run⟩ := a.correct (α:=α) n x ctx r R e h
    have hk : k ≤ t := le
    obtain ⟨lv,body⟩ := b.correct (α:=α) n x (k::ctx) r (R+2*t+1) (by simp [e])
      (by simp only [store_cons,List.length_append,plen,marks_len];omega)
    rw [store_cons] at body
    have hv : v ≤ u := lv
    have drop := dropStep_ok (α:=α) (Routine.home n (input n x)) [marks v] (store ctx r) k M
      (by simp only [bank_cons,List.length_append,plen,marks_len,List.length_cons,M,
        show bank [] = [] from rfl,List.length_nil];omega)
    rw [duo_eq,duo_tail] at drop
    simp only [duo,show bank [] = [] from rfl,List.nil_append] at drop
    have cost := Nat.mul_le_mul_right (regCost M) (show k+1 ≤ M+1 by unfold M;omega)
    exact ⟨hv.trans (Nat.le_add_left _ _),
      (first run (first body (drop.weaken (cost.trans (Nat.le_add_right _ 1))))).weaken
        (Nat.le_add_right _ _)⟩

def bindRead [Fintype γ] (a : Counter input d f) (b : Read input (d+1) h) :
    Read input d (fun n x ctx => h n x (f n x ctx :: ctx)) where
  program := a.program.bind fun _ => b.program.bind fun z => erase.bind fun _ => done z
  time n R :=
    let t := a.time n R
    let u := b.time n (R+2*t+1)
    bindCost t u (R+2*t+2*u+2)
  poly h := by
    have t := a.poly h
    exact bind_poly t (b.poly ((h.add ((Poly.const 2).mul t)).add (Poly.const 1))) h
  correct := by
    intro α n x ctx r R e leR
    let t := a.time n R
    let u := b.time n (R+2*t+1)
    let M := R+2*t+2*u+2
    let k := f n x ctx
    obtain ⟨le,run⟩ := a.correct (α:=α) n x ctx r R e leR
    have hk : k ≤ t := le
    have body := b.correct (α:=α) n x (k::ctx) r (R+2*t+1) (by simp [e])
      (by simp only [store_cons,List.length_append,plen,marks_len];omega)
    rw [store_cons] at body
    have drop := erase_ok (α:=α) (Routine.home n (input n x)) (marks k) (store ctx r) M
      (by simp only [plen,marks_len,M];omega)
    rw [marks_len] at drop
    have cost := Nat.mul_le_mul (show k+1 ≤ M+1 by unfold M;omega)
      (show 50*(M+1) ≤ regCost M by unfold regCost;omega)
    exact (first run (first body (first (drop.weaken cost) (done_ok (h n x (k::ctx)) _ _)))).weaken
      (Nat.le_add_right _ _)

end Counter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
