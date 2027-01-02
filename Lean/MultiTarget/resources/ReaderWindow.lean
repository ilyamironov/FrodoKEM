import ReaderObsDivision
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-! Fixed-width windows at computed offsets in a growing input. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo.Security.Simulation.UniformCircuit Frodo.Security.Simulation.UniformCircuit.Routine
open Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d m : ℕ}
  {f : ∀ n, X n → List ℕ → ℕ}
section
variable {γ : Type} [Fintype γ]
def gather (k : ℕ) (f : ∀ n, X n → List ℕ → Fin k → γ)
    (get : ∀ j, Read input d (fun n z r => f n z r j)) :
    Read input d f := by
  induction k with
  | zero =>
    exact (Read.const (Fin.elim0 : Fin 0 → γ)).congr
      (fun _ _ _ _ => funext fun j => Fin.elim0 j)
  | succ k ih =>
    let more := ih (fun n z r j => f n z r j.succ) (fun j => get j.succ)
    let vec : γ × (Fin k → γ) → Fin (k+1) → γ := fun b j =>
      Fin.cases b.1 b.2 j
    refine (((get 0).pair more).map vec).congr ?_
    intro n z r _
    funext j
    cases j using Fin.cases <;> simp only [vec,Fin.cases_zero,Fin.cases_succ]

end

def index0 (u i : ℕ) [NeZero u] : Fin u := if h : i < u then ⟨i,h⟩ else 0

theorem index0_val (u : ℕ) [NeZero u] (i : Fin u) : index0 u i.val = i := by
  simp only [index0,dite_eq_left i.isLt]

def safe {u : ℕ → ℕ} [∀ n, NeZero (u n)] (i : Counter input d f)
    (size : Streaming.Box.Unary u) :
    Counter input d (fun n z r => (index0 (u n) (f n z r)).val) :=
  ((Read.lt i (Counter.unary size 1)).branchCounter
    (body:=fun b n z r => if b then f n z r else 0)
    (fun b => by cases b; exact Counter.const 0; exact i)).congr (by
      intro n z r _
      by_cases h : f n z r < u n <;> simp [index0,h])

def segment (m : ℕ) (xs : List Bool) (off : ℕ) : Fin m → Option Bool :=
  fun j => xs[off+j.val]?

theorem segment_left {xs : List Bool} (ys : List Bool) {i : ℕ} (h : i+m ≤ xs.length) :
    segment m (xs ++ ys) i = segment m xs i := by
  funext j
  exact List.getElem?_append_left (by omega)

theorem segment_right {xs ys : List Bool} (i : ℕ) :
    segment m (xs ++ ys) (xs.length+i) = segment m ys i := by
  funext j
  simp only [segment,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem segment_injective {α : Type} (enc : α → List Bool)
    (len : ∀ a, (enc a).length = m) (inj : Function.Injective enc) :
    Function.Injective (fun a => segment m (enc a) 0) := by
  intro a b e
  apply inj
  apply List.ext_getElem?
  intro j
  by_cases h : j < m
  · simpa only [segment,Nat.zero_add] using congrFun e ⟨j,h⟩
  · rw [List.getElem?_eq_none (by rw [len];omega),List.getElem?_eq_none (by rw [len];omega)]

theorem segment_bank {α : Type} (enc : α → List Bool)
    (len : ∀ a, (enc a).length = m) {n : ℕ} (g : Fin n → α) (i : Fin n) :
    segment m (List.ofFn (fun j => enc (g j))).flatten (i.val*m) =
      segment m (enc (g i)) 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.zero_mul]
      exact segment_left _ (by simp [len])
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm (j.val*m),
        show m+j.val*m = (enc (g 0)).length+j.val*m by rw [len],segment_right]
      exact ih (fun i => g i.succ) j

theorem segment_inner {xs ys : List Bool} {k i j : ℕ}
    (e : segment k xs i = segment k ys 0) (h : j + m ≤ k) :
    segment m xs (i+j) = segment m ys j := by
  funext l
  simpa only [segment,Nat.zero_add,Nat.add_assoc] using congrFun e ⟨j+l.val,by omega⟩

def window {α : Type} [Nonempty α] (get : ∀ {g : ∀ n, X n → List ℕ → ℕ},
    Counter input d g → Read input d (fun n z r => (input n z)[g n z r]?))
    (off : Counter input d f) (code : α → Fin m → Option Bool) (inj : Function.Injective code)
    (v : ∀ n, X n → List ℕ → α)
    (eq : ∀ n z r, segment m (input n z) (f n z r) = code (v n z r)) :
    Read input d v :=
  ((gather m (fun n z r => segment m (input n z) (f n z r))
    (fun j => get (off.add (Counter.const j.val)))).map (Function.invFun code)).congr (by
      intro n z r _
      rw [eq,Function.leftInverse_invFun inj])

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
