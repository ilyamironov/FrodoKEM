import StructObserve

/-! # The two branches of a parsed observation

Use the original source measurement projections, retaining the entire
source work state, including the two oracle ports and private reply tail.
The proof is for arbitrary amplitudes and arbitrary dirty destination bits. -/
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
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
open Compact
open QuantumDecapInstrument.MeasNoRecord (project)
variable {E : Type} {n : ℕ}
  (l : Place p w u (Fin (Translate.spill p) ⊕ E) (n+1))
  (t : PrivateCoins.Tape p) (T : Table p)

/-- The source's observation label. -/
def label (r : Cursors p w u) (a : Wires p w) := blank p w (a.2.2.2 r.target)

/-- The cursor at the start of the continuation for this label. -/
def resume (r : Cursors p w u) (o : Wires p w) :=
  {r with skip := !(o.2.2.2 0)}

variable [NeZero u]

theorem source_step (r : Cursors p w u) (xs : List (Opcode p)) :
    Source.run T (.observe :: xs) r =
      if r.skip then Source.run T xs {r with skip := false}
      else .observe (label r) (fun o => Source.run T xs (resume r o)) := by
  rw [Source.run]
  rfl

theorem next_eq (r : Cursors p w u) (a : Wires p w) :
    updateState .observe r (a.2.2.2 r.target,(idle p).2) =
      if r.skip then {r with skip := false} else resume r (label r a) := by
  simp [updateState,resume,label,blank]

/-- Placement before or after the step. The cursor r remains in the old
bank, and z holds the destination bits. -/
def place (r : Cursors p w u) (z : Socket p w u → Bool) (rest : E → Bool)
    (a : Wires p w) : Register p (n+1) :=
  let d := Translate.divide p ((view p w) a).1
  StepCircuit.encode l d.1 (inputs (bits r) (idle p)) (one ((bits r) .skip)) z
    (Sum.elim a.2.2.2 (Sum.elim d.2 rest))

def embed (r : Cursors p w u) (z : Socket p w u → Bool) (rest : E → Bool)
    (ψ : State (Wires p w)) : State (Register p (n+1)) :=
  ∑ a, EuclideanSpace.single (place l r z rest a) (ψ a)

theorem parsed_basis (r : Cursors p w u) (z : Socket p w u → Bool)
    (rest : E → Bool) (a : Wires p w) (b : ℂ) :
    Assembly.gate t T (parse n (code l)).boot (EuclideanSpace.single (place l r z rest a) b) =
      EuclideanSpace.single (place l r (write z
        (if r.skip then {r with skip := false} else resume r (label r a))) rest a) b := by
  rw [parse_code,← next_eq]
  let d := Translate.divide p ((view p w) a).1
  exact gates_basis l t T d.1 r (idle p).2 z a.2.2.2 (Sum.elim d.2 rest) b

/-- The actual parsed gate acts on arbitrary superpositions as the sum
of the source's projected branches. A skipped observation makes no split. -/
theorem parsed_step (r : Cursors p w u) (z : Socket p w u → Bool)
    (rest : E → Bool) (ψ : State (Wires p w)) :
    Assembly.gate t T (parse n (code l)).boot (embed l r z rest ψ) =
      if r.skip then embed l r (write z {r with skip := false}) rest ψ
      else ∑ o, embed l r (write z (resume r o)) rest (project (label r) ψ o) := by
  unfold embed
  rw [map_sum]
  by_cases sk : r.skip
  · rw [ite_eq_left sk]
    apply Finset.sum_congr rfl
    intro a _
    rw [parsed_basis,ite_eq_left sk]
  rw [ite_eq_right sk,Finset.sum_comm (s := Finset.univ (α := Wires p w))]
  apply Finset.sum_congr rfl
  intro a _
  rw [parsed_basis,ite_eq_right sk,Finset.sum_eq_single (label r a)]
  · simp [project]
  · intro o _ h
    simp [project,Ne.symm h]
  · simp

/-- A positive-polarity skip bit separates the two recorded branches even
if the destination bank was dirty before the observation. -/
theorem disjoint (r : Cursors p w u) (z : Socket p w u → Bool)
    (rest : E → Bool) (a b : Wires p w) (i j : Bool) (ne : i ≠ j) :
    place l r (write z (resume r (blank p w i))) rest a ≠
      place l r (write z (resume r (blank p w j))) rest b := by
  intro eq
  have e := congrArg (fun x : Register p (n+1) =>
    x.2 (l (.inl (.inr (.inr (dst .skip)))))) eq
  simp [place,StepCircuit.encode,dst,write,bits,resume,blank] at e
  exact ne e

theorem polynomial (p : Profile) {work users extra : ℕ → ℕ}
    (hw : Poly work) (hu : Poly users) (he : Poly extra) :
    Poly (fun n => width p (work n) (users n) (extra n)) ∧
    Poly (fun n => count p (work n) (users n) + 1) ∧
    Poly (fun n => (3*width p (work n) (users n) (extra n)+6)*
      (count p (work n) (users n)+1)) := by
  have s := ((((((Poly.const 3).mul (hw.add (Poly.const 1))).add hu).add
    (Poly.const (replyWidth p))).add (Poly.const 1)).add (Poly.const (latchWidth p)))
  have a := (s.add (Poly.const (replyWidth p + 2))).mul (Poly.const 2)
  have b := ((a.add ((Poly.const 2).add a)).add hw).add ((Poly.const (Translate.spill p)).add he)
  have d := (((Poly.const 4).mul (hw.add (Poly.const 1))).add
    ((Poly.const 2).mul s)).add (Poly.const 1)
  exact ⟨b,d,(((Poly.const 3).mul b).add (Poly.const 6)).mul d⟩

end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
