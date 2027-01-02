import RoutePrintLoop

/-! Clock generation. The proof-only bound in an arbitrary Uniform value
need not be computable. The same transition table can use a larger bound
of the form a*(n+1)^k. Here the second machine actually prints that bound,
including the cases of zero coefficients, zero sizes and zero degrees. -/
namespace Frodo.Security.Simulation.UniformCircuit
noncomputable section
open Routine Routine.Gen
variable {α : Type} {f g : ℕ → ℕ}

theorem copies_add (m k : ℕ) (l : List α) :
    copies (m+k) l = copies m l ++ copies k l := by
  rw [copies,List.replicate_add,List.flatten_append]; rfl

theorem copies_mul (m k : ℕ) (l : List α) :
    copies (m*k) l = copies m (copies k l) := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [Nat.succ_mul, copies_add,ih]
    unfold copies
    rw [List.replicate_succ',List.flatten_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]

theorem copies_single (k : ℕ) (a : α) : copies k [a] = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,List.replicate_succ,List.flatten_cons,List.replicate_succ,← ih]
    rfl

structure Repeater (f : ℕ → ℕ) where
  build : ∀ {α : Type} {x : Stream α}, Gen x → Gen (fun n bs => copies (f n) (x n bs))

namespace Repeater

def size : Repeater (fun n => n) := ⟨Gen.repeatSize⟩

def const : (k : ℕ) → Repeater (fun _ => k)
  | 0 => ⟨fun _ => fixed []⟩
  | k+1 => ⟨fun a => (a.append ((const k).build a)).congr (by
      intro n bs
      unfold copies
      rw [List.replicate_succ,List.flatten_cons])⟩

def add (u : Repeater f) (v : Repeater g) : Repeater (fun n => f n + g n) :=
  ⟨fun a => ((u.build a).append (v.build a)).congr fun _ _ => (copies_add ..).symm⟩

def mul (u : Repeater f) (v : Repeater g) : Repeater (fun n => f n * g n) :=
  ⟨fun a => (u.build (v.build a)).congr fun _ _ => (copies_mul ..).symm⟩

def pow (u : Repeater f) : (k : ℕ) → Repeater (fun n => f n ^ k)
  | 0 => const 1
  | k+1 => (u.pow k).mul u

def unary (u : Repeater f) :
    Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (f n) true) :=
  ((u.build (fixed [true])).congr (y := fun n _ => List.replicate (f n) true)
    (fun _ _ => copies_single _ _)).uniform _ (fun _ => 0) (Poly.const 0) (fun _ _ => rfl)

theorem polynomial (u : Repeater f) : Poly f := by
  simpa using u.unary.output_poly (fun _ => ())

end Repeater

namespace Uniform
variable [Fintype α] {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {output : ∀ n, X n → List α} (u : Uniform input output)

/-- Change only the time certificate. The machine is unchanged. -/
def pad (v : Repeater f) (h : ∀ n, u.time n ≤ f n) : Uniform input output where
  machine := u.machine
  time := f
  polynomial := v.polynomial
  generates n x := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (h n)
    rw [e]
    exact u.machine.emits_more (u.generates n x) k

def withClock : Σ v : Uniform input output,
    Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (v.time n) true) :=
  let a := u.polynomial.choose
  let k := u.polynomial.choose_spec.choose
  let rep := (Repeater.const a).mul ((Repeater.size.add (.const 1)).pow k)
  ⟨u.pad rep u.polynomial.choose_spec.choose_spec, rep.unary⟩

theorem withClock_machine : u.withClock.1.machine = u.machine := rfl

end Uniform
end
end Frodo.Security.Simulation.UniformCircuit
