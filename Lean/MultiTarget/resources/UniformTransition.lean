import UniformSourceCost

/-! Reversible table lookup on two one-hot inputs. Each gate names one
wire in each of three disjoint banks. Only the third bank can be written. -/
namespace Frodo.Security.SeedOnly.UniformGate.StepCircuit
open scoped Classical
noncomputable section
variable {S A : Type*}

def one (s : S) : S → Bool := fun i => decide (i = s)

structure Gate (S A : Type*) where
  state : S
  answer : A
  target : S

/-- The two control wires and the target belong to separate banks even
when their indices coincide. -/
def Gate.apply (g : Gate S A) (x : S → Bool) (y : A → Bool) (out : S → Bool) :
    S → Bool :=
  fun i => out i ^^ ((x g.state && y g.answer) && one g.target i)

def eval (x : S → Bool) (y : A → Bool) (out : S → Bool) :
    List (Gate S A) → (S → Bool)
  | [] => out
  | g :: gs => g.apply x y (eval x y out gs)

theorem eval_affine (x : S → Bool) (y : A → Bool) (out : S → Bool)
    (gs : List (Gate S A)) (i : S) :
    eval x y out gs i = (out i ^^ eval x y (fun _ => false) gs i) := by
  induction gs with
  | nil => simp [eval]
  | cons g gs ih => simp only [eval,Gate.apply,ih,Bool.xor_assoc]

def emit (f : S → A → S) (p : S × A) : Gate S A := ⟨p.1,p.2,f p.1 p.2⟩

private theorem table (f : S → A → S) (s : S) (a : A) (out : S → Bool)
    (l : List (S × A)) (h : l.Nodup) (i : S) :
    eval (one s) (one a) out (l.map (emit f)) i =
      (out i ^^ (decide ((s,a) ∈ l) && one (f s a) i)) := by
  induction l with
  | nil => simp [eval]
  | cons p ps ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,eval,Gate.apply,ih hd]
    by_cases eq : (s,a) = p
    · subst p
      simp [emit,hne,show one s s = true by simp [one],show one a a = true by simp [one]]
    · have off : (one s p.1 && one a p.2) = false := by
        by_cases hs : p.1 = s
        · have ha : p.2 ≠ a := fun ha => eq (Prod.ext hs ha).symm
          simp [one,ha]
        · simp [one,hs]
      simp [emit,off,eq]

variable [Fintype S] [Fintype A]

def circuit (f : S → A → S) : List (Gate S A) :=
  (Finset.univ : Finset (S × A)).toList.map (emit f)

def run (f : S → A → S) (x : S → Bool) (y : A → Bool) (out : S → Bool) :
    S → Bool :=
  eval x y out (circuit f)

theorem run_xor (f : S → A → S) (s : S) (a : A) (out : S → Bool) :
    run f (one s) (one a) out = fun i => out i ^^ one (f s a) i := by
  funext i
  simpa [run,circuit] using table f s a out
    (Finset.univ : Finset (S × A)).toList (Finset.nodup_toList _) i

theorem run_one (f : S → A → S) (s : S) (a : A) :
    run f (one s) (one a) (fun _ => false) = one (f s a) := by
  rw [run_xor]
  funext i
  simp

theorem run_twice (f : S → A → S) (x : S → Bool) (y : A → Bool) (out : S → Bool) :
    run f x y (run f x y out) = out := by
  funext i
  unfold run
  rw [eval_affine,eval_affine x y out,Bool.xor_assoc]
  simp

theorem gate_count (f : S → A → S) :
    (circuit f).length = Fintype.card S * Fintype.card A := by
  simp [circuit,Fintype.card_prod]

/-- Physical wire indices are exactly the two control banks and the
output bank. No ancillary wire occurs in the gate syntax or evaluation. -/
abbrev Wire (S A : Type*) := S ⊕ A ⊕ S

def execute (f : S → A → S) (b : Wire S A → Bool) : Wire S A → Bool
  | .inl s => b (.inl s)
  | .inr (.inl a) => b (.inr (.inl a))
  | .inr (.inr i) => run f (fun s => b (.inl s)) (fun a => b (.inr (.inl a)))
      (fun s => b (.inr (.inr s))) i

theorem reversible (f : S → A → S) : Function.Involutive (execute f) := by
  intro b
  funext j
  rcases j with s | a | i
  · rfl
  · rfl
  · exact congrFun (run_twice f (fun s => b (.inl s)) (fun a => b (.inr (.inl a)))
      (fun s => b (.inr (.inr s)))) i

theorem wire_count (S A : Type*) [Fintype S] [Fintype A] :
    Fintype.card (Wire S A) = 2 * Fintype.card S + Fintype.card A := by
  simp only [Wire,Fintype.card_sum]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.StepCircuit
