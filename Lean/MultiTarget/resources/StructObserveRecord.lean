import StructObserveSemantics
import MatHeaderLocal
import MatHeaderAlong
import ControlMemory

/-! # Exact history transposition for a binary observation

Control.record swaps the blank label and the observed label. XOR on a
fresh cell would change other dirty histories. This construction implements
the literal transposition on every record bit string, including invalid codes.
Only the a + 3 selected scratch wires have to be zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
namespace Record
open Physical.HeaderGate Rewind
variable {a n k d : ℕ}

/-- Specializing the frame comparison to a singleton header reduces
all of its header reads to X, and all of its header swaps to identity. -/
def lower (p : Profile) : Atom Unit n → Local (Header p) n
  | .cx i j => .cx i j
  | .ccx i j t => .ccx i j t
  | .read _ i => .x i
  | .swap _ _ i => .cx i i

theorem lower_pull (g : Atom Unit n) (h : Header p) (x : Word n)
    (ψ : State (Register p n)) :
    (lower p g).run ψ (h,(act g ((),x)).2) = ψ (h,x) := by
  cases g with
  | cx i j =>
    by_cases e : i ≠ j
    · rw [lower,Local.run,dite_eq_left e,act,ite_eq_left e]
      exact toggle_put h x j (fun v => v.2 i) _ _
    rw [lower,Local.run,dite_eq_right e,act,ite_eq_right e]; rfl
  | ccx i j t =>
    by_cases e : i ≠ t ∧ j ≠ t ∧ i ≠ j
    · rw [lower,Local.run,dite_eq_left e,act,ite_eq_left e]
      exact toggle_put h x t (fun v => v.2 i && v.2 j) _ _
    rw [lower,Local.run,dite_eq_right e,act,ite_eq_right e]; rfl
  | read v i =>
    cases v
    rw [lower,Local.run,act]
    exact toggle_put h x i (fun _ => true) _ _
  | swap u v i =>
    rw [lower,Local.run,dite_eq_right (by simp),act]
    rfl

def emit (p : Profile) (g : Atom Unit n) : Op p n := .localGate (lower p g)

variable (t : PrivateCoins.Tape p) (T : Table p)

theorem sequence_pull (gs : List (Atom Unit n)) (h : Header p) (x : Word n)
    (ψ : State (Register p n)) :
    Assembly.gate t T (block (gs.map (emit p))) ψ (h,(Physical.HeaderGate.run gs ((),x)).2) =
      ψ (h,x) := by
  induction gs generalizing x ψ with
  | nil => rfl
  | cons g gs ih =>
    exact (ih (act g ((),x)).2 ((lower p g).run ψ)).trans (lower_pull g h x ψ)

variable (j : Scratch a k) (z : Word a) (y : Bool → Word a) (i : Fin n)

def atoms : List (Atom Unit ((a+n)+k)) :=
  move j ((),z) ((),y true) i ++ [.read () (work a k i)] ++
  move j ((),z) ((),y false) i ++ [.read () (work a k i)]

private theorem flip_run (r : Word k) (s : Unit × Word a) (x : Word n) :
    Runs [.read () (work a k i)] (pack r s x) (pack r s (put x i true)) := by
  rcases s with ⟨⟨⟩,s⟩
  simp [Runs,Physical.HeaderGate.run,act,pack,packed_put]

theorem atoms_run (r : Word k) (free : clean j r) (s : Word a) (x : Word n) :
    Runs (atoms j z y i) ((),packed s x r) ((),packed (Equiv.swap z (y (x i)) s) x r) := by
  let q := trans ((),s) ((),z) ((),y true) (x i)
  have first := move_run j r free ((),s) ((),z) ((),y true) x i
  have second := move_run j r free q ((),z) ((),y false) (put x i true) i
  have out := ((first.join (flip_run i r q x)).join second).join
    (flip_run i r _ (put x i true))
  have sw (v : Word a) : Equiv.swap ((),z) ((),v) ((),s) = ((),Equiv.swap z v s) := by
    by_cases hz : s = z
    · subst s; simp
    by_cases hv : s = v
    · subst s; simp
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hz) (by simpa using hv),
      Equiv.swap_apply_of_ne_of_ne hz hv]
  unfold q at out
  cases hx : x i <;> simpa [atoms,pack,Physical.HeaderGate.trans,hx,sw] using out

theorem record_pull (r : Word k) (free : clean j r) (h : Header p) (s : Word a)
    (x : Word n) (ψ : State (Register p ((a+n)+k))) :
    Assembly.gate t T (block ((atoms j z y i).map (emit p))) ψ
      (h,packed (Equiv.swap z (y (x i)) s) x r) = ψ (h,packed s x r) := by
  have out := sequence_pull t T (atoms j z y i) h (packed s x r) ψ
  have step := atoms_run j z y i r free s x
  unfold Runs at step
  rw [step] at out
  exact out

theorem atom_bound : (atoms j z y i).length ≤ 34*a+32 := by
  simp only [atoms,List.length_append,List.length_singleton]
  have b₀ := move_bound j ((),z) ((),y false) i
  have b₁ := move_bound j ((),z) ((),y true) i
  omega

private theorem atom_price (p : Profile) (q : ℕ) (gs : List (Atom Unit n)) :
    ((gs.map (emit p)).map (Op.physical q)).sum = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
    cases g <;> rfl

theorem price (p : Profile) (q : ℕ) :
    blockPhysical q ((atoms j z y i).map (emit p)) ≤ 34*a+33 := by
  rw [blockPhysical,atom_price]
  exact Nat.succ_le_succ (atom_bound j z y i)

def listing (p : Profile) (m : Scratch a (k+1)) :
    Assembler.Listing p ((a+n)+k) := ⟨(atoms m z y i).map (emit p),[],[],0⟩

def code (p : Profile) (m : Scratch a (k+1)) := Assembler.emit (listing z y i p m)

theorem parse_code (p : Profile) (m : Scratch a (k+1)) :
    (parse ((a+n)+k) (code z y i p m)).boot = block ((atoms m z y i).map (emit p)) := by
  rw [code,Assembler.parse_emit]
  rfl

theorem code_bound (p : Profile) (m : Scratch a (k+1)) :
    (code z y i p m).length ≤ (3*((a+n)+k)+6)*(34*a+33) := by
  apply (Assembler.emit_le (listing z y i p m)).trans
  apply Nat.mul_le_mul_left
  simpa [Assembler.size,listing] using Nat.succ_le_succ (atom_bound m z y i)

variable {I Y : Type} [Fintype I] [Fintype Y]

theorem mapped (e : Y ↪ Word a) (s u v : Y) :
    Equiv.swap (e u) (e v) (e s) = e (Equiv.swap u v s) := by
  by_cases hu : s = u
  · subst s; simp
  by_cases hv : s = v
  · subst s; simp
  rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hu) (e.injective.ne hv),
    Equiv.swap_apply_of_ne_of_ne hu hv]

/-- The lower history, source data and oracle header are spectators. -/
def putRecord (e : Y ↪ Word a) (f : Control.Space I Y d → Register p n) (r : Word k)
    (v : Y × Control.Space I Y d) : Register p ((a+n)+k) :=
  ((f v.2).1,packed (e v.1) (f v.2).2 r)

end Record
end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
