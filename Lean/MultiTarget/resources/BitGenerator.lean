import BitBudget
import UniformMachine

/-! Explicit polynomial transformation from machine control and runtime
bounds to the charged setup, printing and workspace bounds. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitBudget
open Simulation UniformCircuit

def plus : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: plus as bs

theorem plus_eval (a b : List ℕ) (s : ℕ) :
    eval (plus a b) s = eval a s + eval b s := by
  induction a generalizing b with
  | nil => simp [plus,eval]
  | cons x xs ih =>
    cases b with
    | nil => simp [plus,eval]
    | cons y ys => rw [plus,eval,eval,eval,ih,Nat.mul_add]; omega

theorem multiple (cs : List ℕ) (k s : ℕ) :
    eval (cs.map (k*·)) s = k * eval cs s := by
  induction cs with
  | nil => simp [eval]
  | cons c cs ih => rw [List.map_cons,eval,eval,ih]; ring

/-- A concrete coefficient list for accounting. -/
def overhead (cs : List ℕ) :=
  plus [54,74,32] (plus (cs.map (96*·)) (0 :: cs.map (6*·)))

def ram (s g : ℕ) :=
  (g+1) + 3*(s+s+3+2*g) + (23+2*s+1)*g

theorem overhead_eq (cs : List ℕ) (s : ℕ) :
    let g := eval cs s
    eval (overhead cs) s = 3*g + (2*s+2)*(16*s+12) + 3*ram s g := by
  intro g
  simp only [overhead,plus_eval,eval,multiple]
  simp only [ram,g]
  ring

variable {α : Type} [Fintype α] {X : ℕ → Type}
  {input : ∀ n, X n → List Bool} {output : ∀ n, X n → List α}

def Fits (m : Uniform input output) (n g : ℕ) :=
  m.machine.states ≤ g ∧ m.time n ≤ g

theorem ram_le (m : Uniform input output) {n s g a : ℕ} (h : Fits m n g)
    (idx : n ≤ s) (len : a ≤ s) (sym : symbolWidth α ≤ 23+2*s) :
    m.space n a ≤ ram s g := by
  rcases h with ⟨a,b⟩
  unfold Uniform.space Machine.space ram
  gcongr

theorem fits_of_cost (m : Uniform input output) {n g a : ℕ}
    (time : m.time n ≤ g) (space : m.space n a ≤ g) :
    Fits m n g := by
  unfold Uniform.space Machine.space at space
  exact ⟨by omega,time⟩

theorem bool_width (s : ℕ) : symbolWidth Bool ≤ 23+2*s := by
  unfold symbolWidth
  rw [Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

end Frodo.Security.SeedOnly.UniformGate.BitBudget
