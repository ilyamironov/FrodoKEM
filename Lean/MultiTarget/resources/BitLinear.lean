import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! Two maps F and G with F + G = I. Emit transvections directly.
Pairs take two gates per map. One final triple handles odd widths.
Every list is a circuit on the declared wire indices. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitLinear

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Step (n : ℕ) := Fin n × Fin n
abbrev Path (n : ℕ) := List (Step n)
variable {n m : ℕ}

def add (x y : Row n) : Row n := fun i => x i ^^ y i
def act (s : Step n) (x : Row n) : Row n := fun i =>
  if i = s.2 ∧ s.1 ≠ s.2 then x i ^^ x s.1 else x i
def run (l : Path n) (x : Row n) := l.foldl (fun y s => act s y) x

@[simp] theorem run_nil (x : Row n) : run [] x = x := rfl
theorem run_cons (s : Step n) (l : Path n) (x : Row n) :
    run (s::l) x = run l (act s x) := rfl
theorem join (l r : Path n) (x : Row n) : run (l++r) x = run r (run l x) :=
  List.foldl_append

@[simp] theorem twice (s : Step n) (x : Row n) : act s (act s x) = x := by
  funext i
  by_cases e : s.1 = s.2
  · simp [act,e]
  · simp [act,e]; split <;> simp

theorem reverse (l : Path n) (x : Row n) : run l.reverse (run l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => rw [List.reverse_cons,join,run_cons s l,ih,run_cons,run_nil,twice]

theorem linear (l : Path n) (x y : Row n) : run l (add x y) = add (run l x) (run l y) := by
  induction l generalizing x y with
  | nil => rfl
  | cons s l ih =>
    have a : act s (add x y) = add (act s x) (act s y) := by
      funext i
      unfold act add
      by_cases h : i = s.2 ∧ s.1 ≠ s.2
      · simp only [ite_eq_left h]
        simp [Bool.xor_left_comm,Bool.xor_comm]
      · simp only [ite_eq_right h]
    rw [run_cons,a,ih,run_cons,run_cons]

def pair (side : Bool) : Path 2 :=
  if side then [(1,0),(0,1)] else [(0,1),(1,0)]

def triple (side : Bool) : Path 3 :=
  if side then [(0,1),(1,0),(2,1),(1,2)] else [(1,0),(0,2),(2,1)]

def place (f : Fin n → Fin m) (l : Path n) : Path m :=
  l.map (fun e => (f e.1,f e.2))

def frame (a : Path n) (b : Path m) : Path (n+m) :=
  place (Fin.castAdd m) a ++ place (Fin.natAdd n) b

def network (side : Bool) : (n : ℕ) → Path n
  | 0 => []
  | 1 => []
  | 2 => pair side
  | 3 => triple side
  | n+4 => frame (n:=n+2) (m:=2) (network side (n+2)) (pair side)

theorem projection (f : Fin n → Fin m) (inj : Function.Injective f) (l : Path n)
    (x : Row m) : run (place f l) x ∘ f = run l (x ∘ f) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    have eq : act (f s.1,f s.2) x ∘ f = act s (x ∘ f) := by
      funext i; simp [act,inj.eq_iff]
    rw [show place f (s::l) = (f s.1,f s.2) :: place f l from rfl,run_cons,ih,eq,run_cons]

theorem outside (f : Fin n → Fin m) (l : Path n) (x : Row m) (j : Fin m)
    (off : ∀ i, j ≠ f i) : run (place f l) x j = x j := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [show place f (s::l) = (f s.1,f s.2) :: place f l from rfl,run_cons,ih]
    simp [act,off]

theorem left (a : Path n) (b : Path m) (x : Row (n+m)) :
    run (frame a b) x ∘ Fin.castAdd m = run a (x ∘ Fin.castAdd m) := by
  rw [frame,join,← projection (Fin.castAdd m) (by intro i j h; simpa using h)]
  funext i
  exact outside _ _ _ _ (fun j h => by
    have c := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at c; omega)

theorem right (a : Path n) (b : Path m) (x : Row (n+m)) :
    run (frame a b) x ∘ Fin.natAdd n = run b (x ∘ Fin.natAdd n) := by
  rw [frame,join,projection (Fin.natAdd n) (by intro i j h; simpa using h)]
  apply congrArg (run b)
  funext i
  exact outside _ _ _ _ (fun j h => by
    have c := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at c; omega)

def Good (a b : Path n) := ∀ x, add (run a x) (run b x) = x

private theorem pair_ok : Good (pair false) (pair true) := by
  intro x; funext i; fin_cases i <;>
    cases x0 : x 0 <;> cases x1 : x 1 <;> simp [pair,run,act,add,x0,x1]

private theorem triple_ok : Good (triple false) (triple true) := by
  intro x; funext i; fin_cases i <;>
    cases x0 : x 0 <;> cases x1 : x 1 <;> cases x2 : x 2 <;>
    simp [triple,run,act,add,x0,x1,x2]

theorem combine {a b : Path n} {c d : Path m} (h : Good a b) (k : Good c d) :
    Good (frame a c) (frame b d) := by
  intro x; funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change add (run (frame a c) x ∘ Fin.castAdd m) (run (frame b d) x ∘ Fin.castAdd m) j = _
    rw [left,left,h]; rfl
  · intro j
    change add (run (frame a c) x ∘ Fin.natAdd n) (run (frame b d) x ∘ Fin.natAdd n) j = _
    rw [right,right,k]; rfl

theorem good : ∀ n, 2 ≤ n → Good (network false n) (network true n)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => pair_ok
  | 3, _ => triple_ok
  | n+4, _ => combine (good (n+2) (by omega)) pair_ok

def gates (n : ℕ) := 4*n + 2*(n%2)

theorem count : ∀ n, 2 ≤ n →
    2*((network false n).length + (network true n).length) = gates n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => rfl
  | 3, _ => rfl
  | n+4, _ => by
    have h := count (n+2) (by omega)
    simp only [network,frame,place,List.length_append,List.length_map,gates,
      show (pair false).length = 2 from rfl,show (pair true).length = 2 from rfl] at h ⊢
    omega

end Frodo.Security.SeedOnly.UniformGate.BitLinear
