import RoutePrintCore
import Mathlib.Data.Fintype.OfMap

/-! Nested, size-indexed repetition with a single binary work tape.
Each loop pushes a false delimiter followed by one true cell per size bit.
A body restores both heads and the enclosing stack before returning. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine
noncomputable section
set_option linter.unusedSectionVars false

def stack (l : List Bool) : Tape := ⟨(l.map some).tail,(l.map some).head?.join,[]⟩
def more (l : List Bool) : Tape := ⟨l.map some,none,[]⟩
def pos (l r : List Bool) : Tape := ⟨l.map some,(r.map some).head?.join,(r.map some).tail⟩
def back (l r : List Bool) : Tape := ⟨(l.map some).tail,(l.map some).head?.join,r.map some⟩
def home (n : ℕ) (bs : List Bool) := pos [] (List.replicate n true ++ false :: bs)

variable {α S R : Type}

def returnLeft (s : S) (ret : Option S) (a b : Cell) : Act S α :=
  if a.isSome then ⟨some s,.left,.stay,b,none⟩ else ⟨ret,.right,.stay,b,none⟩

theorem rewind (c : Code S α) (s : S) (ret : Option S) (eq : c s = returnLeft s ret)
    (l r : List Bool) (w : Tape) :
    Run c (some s) (back l r) w ret (pos [] (l.reverse ++ r)) w [] (l.length+1) := by
  induction l generalizing r with
  | nil =>
    exact .step ⟨ret,.right,.stay,w.head,none⟩ (by rw [eq]; rfl) .done
  | cons b l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .step ⟨some s,.left,.stay,w.head,none⟩ (by rw [eq]; rfl) (ih (b :: r))

abbrev Stream (α : Type) := ℕ → List Bool → List α

/-- Routines may be linked without sharing state spaces. A time bound can
be instantiated at any polynomial packet-length function. -/
structure Gen (y : Stream α) where
  State : Type
  finite : Fintype State
  code : Code State α
  start : State
  cost : ℕ → ℕ → ℕ
  poly : ∀ {size : ℕ → ℕ}, Poly size → Poly (fun n => cost n (size n))
  correct : ∀ n bs st, Run code (some start) (home n bs) (stack st)
    none (home n bs) (stack st) (y n bs) (cost n bs.length)

namespace Gen
variable {x y : Stream α} (a : Gen x) (b : Gen y)

def congr (h : ∀ n bs, x n bs = y n bs) : Gen y :=
  { a with correct := fun n bs st => by rw [← h]; exact a.correct n bs st }

def atom (e : Option α) : Gen (fun _ _ => e.toList) where
  State := Unit
  finite := inferInstance
  start := ()
  code _ _ w := ⟨none,.stay,.stay,w,e⟩
  cost _ _ := 1
  poly _ := Poly.const 1
  correct _ _ _ := by
    rw [← List.append_nil e.toList]
    exact .step ⟨none,.stay,.stay,_,e⟩ rfl .done

def joinCode : Code (a.State ⊕ b.State) α
  | .inl z => a.code.lift Sum.inl (some (.inr b.start)) z
  | .inr z => b.code.lift Sum.inr none z

def append : Gen (fun n bs => x n bs ++ y n bs) where
  State := a.State ⊕ b.State
  finite := by
    letI := a.finite
    letI := b.finite
    exact inferInstance
  start := .inl a.start
  code := joinCode a b
  cost n k := a.cost n k + b.cost n k
  poly h := (a.poly h).add (b.poly h)
  correct n bs st := by
    have hl := (a.correct n bs st).lift (joinCode a b) Sum.inl (some (.inr b.start)) (fun _ => rfl)
    have hr := (b.correct n bs st).lift (joinCode a b) Sum.inr none (fun _ => rfl)
    exact hl.trans hr

def fixed : (l : List α) → Gen (fun _ _ => l)
  | [] => atom none
  | e :: es => (atom (some e)).append (fixed es)

section
variable {X : ℕ → Type} (input : ∀ n, X n → List Bool) (size : ℕ → ℕ)
    (poly : Poly size) (exactSize : ∀ n z, (input n z).length = size n)

def uniform [Fintype α] : Uniform input (fun n z => x n (input n z)) := by
  letI := a.finite
  refine ⟨machine a.code a.start,fun n => a.cost n (size n),a.poly poly,?_⟩
  intro n z
  rw [← exactSize n z]
  apply emits
  have home_eq (l : List Bool) : Tape.load l = pos [] l := by cases l <;> rfl
  rw [home_eq]
  exact a.correct n _ []
end

inductive Loop
  | openStack | mark | scan | rewind | next
  deriving DecidableEq


instance : Fintype Loop :=
  Fintype.ofInjective (fun z : Loop => match z with
    | .openStack => (0 : Fin 5)
    | .mark => 1
    | .scan => 2
    | .rewind => 3
    | .next => 4) (by intro x y; cases x <;> cases y <;> decide)

def repeatCode : Code (Loop ⊕ a.State) α
  | .inr z => a.code.lift Sum.inr (some (.inl .next)) z
  | .inl .openStack => fun _ b => ⟨some (.inl .mark),.stay,.right,b,none⟩
  | .inl .mark => fun _ _ => ⟨some (.inl .scan),.stay,.right,some false,none⟩
  | .inl .scan => fun i _ =>
    if i = some true then ⟨some (.inl .scan),.right,.right,some true,none⟩
    else ⟨some (.inl .rewind),.left,.left,none,none⟩
  | .inl .rewind => returnLeft (.inl .rewind) (some (.inl .next))
  | .inl .next => fun _ b =>
    if b = some true then ⟨some (.inr a.start),.stay,.left,none,none⟩
    else ⟨none,.stay,.left,none,none⟩

theorem scan (bs : List Bool) (n : ℕ) (l st : List Bool) :
    Run (repeatCode a) (some (.inl .scan)) (pos l (List.replicate n true ++ false :: bs))
      (more st) (some (.inl .rewind)) (back (List.replicate n true ++ l) (false :: bs))
      (stack (List.replicate n true ++ st)) [] (n+1) := by
  induction n generalizing l st with
  | zero => exact .step ⟨some (.inl .rewind),.left,.left,none,none⟩ rfl .done
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    rw [show true :: List.replicate n true = List.replicate n true ++ [true] from
      (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)]
    rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append]
    exact .step ⟨some (.inl .scan),.right,.right,some true,none⟩ rfl
      (ih (true :: l) (true :: st))

def copies (k : ℕ) (l : List α) := (List.replicate k l).flatten

theorem iterate (n m : ℕ) (bs st : List Bool) :
    Run (repeatCode a) (some (.inl .next)) (home n bs)
      (stack (List.replicate m true ++ false :: st)) none (home n bs) (stack st)
      (copies m (x n bs)) (m*(a.cost n bs.length + 1) + 1) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact .step ⟨none,.stay,.left,none,none⟩ rfl .done
  | succ m ih =>
    have h := (a.correct n bs (List.replicate m true ++ false :: st)).lift
      (repeatCode a) Sum.inr (some (.inl .next)) (fun _ => rfl)
    rw [copies,List.replicate_succ,List.replicate_succ,List.flatten_cons,List.cons_append,
      Nat.succ_mul, Nat.add_comm (m*_),
      show a.cost n bs.length + 1 + m * (a.cost n bs.length + 1) + 1 =
        a.cost n bs.length + (m * (a.cost n bs.length + 1) + 1) + 1 by omega]
    exact .step ⟨some (Sum.inr a.start : Loop ⊕ a.State),.stay,.left,none,none⟩ rfl (h.trans ih)

def repeatSize : Gen (fun n bs => copies n (x n bs)) where
  State := Loop ⊕ a.State
  finite := by letI := a.finite; exact inferInstance
  start := .inl .openStack
  code := repeatCode a
  cost n k := (n+1 + (n+1)) + (n*(a.cost n k+1)+1) + 1 + 1
  poly h := by
    have one := Poly.const 1
    have inc := Poly.size.add one
    exact ((((inc.add inc).add ((Poly.size.mul ((a.poly h).add one)).add one)).add one).add one)
  correct n bs st := by
    have head := scan a bs n [] (false :: st)
    rw [List.append_nil] at head
    have tail := rewind (repeatCode a) (.inl .rewind) (some (.inl .next)) rfl
      (List.replicate n true) (false :: bs) (stack (List.replicate n true ++ false :: st))
    rw [List.reverse_replicate,List.length_replicate] at tail
    have h := (head.trans tail).trans (iterate a n n bs st)
    have eq : shift (stack st) .right = more st := by cases st <;> rfl
    refine .step ⟨some (.inl .mark),.stay,.right,(stack st).head,none⟩ rfl ?_
    change Run _ _ _ (shift (stack st) .right) _ _ _ _ _
    rw [eq]
    exact .step ⟨some (.inl .scan),.stay,.right,some false,none⟩ rfl h

end Gen
end
end Frodo.Security.Simulation.UniformCircuit.Routine
