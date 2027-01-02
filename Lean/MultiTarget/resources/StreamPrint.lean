import StreamPrefix
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}


open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {output : ∀ n, X n → List α}

structure Printer (input : ∀ n, X n → Bits) (output : ∀ n, X n → List α) where
  program : Box α Unit
  time : ℕ → ℕ → ℕ
  poly : ∀ {R : ℕ → ℕ}, Poly R → Poly (fun n => time n (R n))
  correct : ∀ n x (r : Bits) R, r.length ≤ R → program.OK (Routine.home n (input n x)) (Box.home [] r)
    () (Routine.home n (input n x)) (Box.home [] r) (output n x) (time n R)

def Printer.uniform [Fintype α] (p : Printer input output) : Uniform input output := by
  let a := p.program
  letI := a.finite
  let c : Code a.State α := fun s i w => (a.step s i w).step (a.enter id (fun _ => none))
  refine ⟨machine c a.start,fun n => p.time n 0,p.poly (Poly.const 0),?_⟩
  intro n x
  obtain ⟨k,hk,h⟩ := p.correct n x [] 0 le_rfl a.State c id (fun _ => none) (by intros;rfl)
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le hk
  rw [e]
  apply Machine.emits_more
  apply emits
  have load (l : Bits) : Tape.load l = pos [] l := by cases l <;> rfl
  rw [load]
  exact h

def reserve (s n k u t R : ℕ) := n+R+2*k+2*s*k+s+7+s*u+2*t

theorem reserve_poly (s : ℕ) {k u t R : ℕ → ℕ} (hk : Poly k) (hu : Poly u)
    (ht : Poly t) (hR : Poly R) : Poly (fun n => reserve s n (k n) (u n) (t n) (R n)) := by
  have h := ((Poly.size.add hR).add ((Poly.const 2).mul hk)).add ((Poly.const (2*s)).mul hk)
  exact (((h.add (Poly.const s)).add (Poly.const 7)).add ((Poly.const s).mul hu)).add
    ((Poly.const 2).mul ht)

theorem unary_poly {u : ℕ → ℕ} (g : Unary u) : Poly u := by
  simpa using g.output_poly (fun _ => ())

def Printer.ofPrefix [Fintype α] {u : ℕ → ℕ} (g : Unary u) (s : ℕ)
    {Y : ℕ → Type} {src : ∀ n, Y n → Bits} {out : ∀ n, Y n → List α}
    (a : Uniform src out) (proj : ∀ n, X n → Y n)
    (len : ∀ n x, (src n (proj n x)).length = s*u n)
    (pref : ∀ n x, ∃ ys, input n x = src n (proj n x) ++ ys) :
    Printer input (fun n x => out n (proj n x)) where
  program := copyRun g.machine s a.machine write
  time n R := copyCost n (g.time n) (a.time n) (reserve s n (g.time n) (u n) (a.time n) R)
  poly hR := copyCost_poly g.polynomial a.polynomial
    (reserve_poly s g.polynomial (unary_poly g) a.polynomial hR)
  correct n x r R hR := by
    obtain ⟨ys,eq⟩ := pref n x
    rw [eq]
    let B := reserve s n (g.time n) (u n) (a.time n) R
    have h := copyRun_ok g s a.machine write (fun b => [b]) (fun _ => r)
      n (src n (proj n x)) ys (out n (proj n x)) (a.time n) B (len n x)
      (by unfold B reserve;omega)
      (by rw [len];unfold B reserve;omega)
      (by intros;unfold B reserve;omega)
      (by intro b zs p _ _ _; exact (write_ok b _ _).weaken
            (Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))))
      (a.generates n (proj n x))
    have one (l : List α) : l.flatMap (fun b => [b]) = l := by
      induction l <;> simp [*]
    rw [one] at h
    exact h

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
