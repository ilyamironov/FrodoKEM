import UniformFlagWrite

/-! Phase on the complement of the initial label. Each ladder step
uses one three-bit Toffoli with fixed polarity and one fresh target.
The inverse pass restores every scratch bit. -/
namespace Frodo.Security.SeedOnly.UniformGate
open QuantumPuncture QuantumPuncture.Rewind Simulation
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {J K : Type} [Fintype K] [Fintype J] {w : ℕ}

open private Rewind.phase_apply from SecurityProofs.Quantum.Rewind

/-- The first control is the previous stage (initially the none bit).
The second control is one workspace wire with a fixed polarity. -/
def conjunction (polarity flag x target : Bool) : Bool :=
  Bool.xor target (flag && decide (x = polarity))

theorem conjunction_twice (polarity flag x target : Bool) :
    conjunction polarity flag x (conjunction polarity flag x target) = target := by
  cases polarity <;> cases flag <;> cases x <;> cases target <;> rfl

abbrev LadderResult (n : ℕ) := (Fin n → Bool) × ℂ × ℕ

/-- The forward and inverse controls at each level have the same
polarity. The phase acts on zero, as required by the complement. -/
def ladder : (n : ℕ) → Bool → (Fin n → Bool) → (Fin n → Bool) →
    (Fin n → Bool) → ℂ → LadderResult n
  | 0, b, _, _, r, z => (r, zGate false b z, 1)
  | n+1, b, x, y, r, z =>
    let next := conjunction (y 0) b (x 0) (r 0)
    let inner := ladder n next (Fin.tail x) (Fin.tail y) (Fin.tail r) z
    let restored := conjunction (y 0) b (x 0) next
    (Fin.cons restored inner.1, inner.2.1, 1 + inner.2.2 + 1)

theorem ladder_count (b : Bool) (x y r : Fin w → Bool) (z : ℂ) :
    (ladder w b x y r z).2.2 = 2*w+1 := by
  induction w generalizing b with
  | zero => rfl
  | succ w ih =>
    simp only [ladder, ih]
    omega

theorem ladder_restore (b : Bool) (x y r : Fin w → Bool) (z : ℂ) :
    (ladder w b x y r z).1 = r := by
  induction w generalizing b with
  | zero => rfl
  | succ w ih =>
    simp only [ladder, ih, conjunction_twice]
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]

private theorem head_tail {x y : Fin (w+1) → Bool} :
    x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨a,c⟩
    funext i
    cases i using Fin.cases with
    | zero => exact a
    | succ j => exact congrFun c j

theorem ladder_sign (b : Bool) (x y : Fin w → Bool) (z : ℂ) :
    (ladder w b x y (fun _ => false) z).2.1 = if b = true ∧ x = y then z else -z := by
  induction w generalizing b with
  | zero =>
    have h : x = y := funext fun i => Fin.elim0 i
    cases b <;> simp [ladder,zGate,h]
  | succ w ih =>
    change (ladder w (conjunction (y 0) b (x 0) false) (Fin.tail x) (Fin.tail y)
      (fun _ => false) z).2.1 = _
    rw [ih]
    simp [conjunction,head_tail,and_assoc]

theorem initial_exact (enc : K ↪ (Fin w → Bool)) (initial : K)
    (x : State (Flag.Joint J K)) (a : Option J) (i : K) :
    ladder w (hot a none) (enc i) (enc initial) (fun _ => false) (x (a,i)) =
      (fun _ => false, phase ({(none,initial)}ᶜ) x (a,i), 2*w+1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact ladder_restore ..
  · simp only [ladder_sign,Rewind.phase_apply]
    cases a <;> simp [hot,enc.injective.eq_iff]
  · exact ladder_count ..

/-- All these bounds are independent of the selected work bit and label.
The first term is the cost of a flag write, the next is the cost of either
single-wire sign, and the third includes both sweeps of the ladder. -/
theorem counts (t w : ℕ) :
    writeCode.length ≤ flagRate t w ∧ 1 ≤ flagRate t w ∧
    2*w+1 ≤ flagRate t w ∧ 2*t+2+2*w ≤ flagRate t w := by
  simp only [flagRate,write_count]
  omega



/-! Expand both polarities into ordinary X, T and Toffoli gates. -/
inductive Single where
  | x
  | t
  deriving DecidableEq

def tRoot := Complex.exp (((Real.pi/4:ℝ) : ℂ) * Complex.I)

theorem tRoot_pow : tRoot ^ 4 = -1 := by
  rw [tRoot,←Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

def phaseSequence : Bool → List Single
  | true => [.t,.t,.t,.t]
  | false => [.x,.t,.t,.t,.t,.x]

def singleAct (r : Bool × ℂ) : Single → Bool × ℂ
  | .x => (!r.1, r.2)
  | .t => (r.1, if r.1 then tRoot * r.2 else r.2)

theorem phase_decomposition (polarity b : Bool) (z : ℂ) :
    (phaseSequence polarity).foldl singleAct (b,z) = (b,zGate polarity b z) ∧
    (phaseSequence polarity).length ≤ 6 := by
  have H : tRoot * (tRoot * (tRoot * (tRoot * z))) = -z := by
    rw [show tRoot * (tRoot * (tRoot * (tRoot * z))) = tRoot ^ 4 * z by ring, tRoot_pow,neg_one_mul]
  cases polarity <;> cases b <;> simp [phaseSequence,singleAct,zGate,H]

inductive Triple where
  | x
  | ccx
  deriving DecidableEq

def tripleSequence : Bool → List Triple
  | true => [.ccx]
  | false => [.x,.ccx,.x]

def tripleAct (flag : Bool) (r : Bool × Bool) : Triple → Bool × Bool
  | .x => (!r.1, r.2)
  | .ccx => (r.1, Bool.xor r.2 (flag && r.1))

theorem conjunction_decomposition (p b x r : Bool) :
    (tripleSequence p).foldl (tripleAct b) (x,r) = (x,conjunction p b x r) ∧
    (tripleSequence p).length ≤ 3 := by
  cases p <;> cases b <;> cases x <;> cases r <;> decide

/-- Generated for a known initial word. Each positive-control sequence
appears twice, including the cleanup sweep. -/
def reflectionCost : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => (phaseSequence false).length
  | n+1, y => 2 * (tripleSequence (y 0)).length + reflectionCost n (Fin.tail y)

theorem reflection_bound (y : Fin w → Bool) :
    reflectionCost w y ≤ 6*w + 6 := by
  induction w with
  | zero => exact (phase_decomposition false false 0).2
  | succ w ih =>
    rw [reflectionCost]
    have h := (conjunction_decomposition (y 0) false false false).2
    specialize ih (Fin.tail y)
    omega

theorem elementary (t : ℕ) (y : Fin w → Bool) (polarity : Bool) :
    reflectionCost w y ≤ flagRate t w ∧
    (phaseSequence polarity).length ≤ flagRate t w ∧
    writeCode.length ≤ flagRate t w ∧ 2*t+2+2*w ≤ flagRate t w := by
  have h := reflection_bound y
  have h' := (phase_decomposition polarity false 0).2
  simp only [flagRate,write_count]
  omega


end
end Frodo.Security.SeedOnly.UniformGate
