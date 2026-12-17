import ControlAPI
import SecurityProofs.Quantum.ChallengeCell

/-! Exact direct sums of matched probes, including the common unmarked subspace.
One line on a controlled register has the maximum cost of its branches. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000

structure Line (I J M H : Type) [Fintype I] (msg : H → J → M) (k : ℕ) where
  probe : Probe I J M
  change : H → Unitary I
  bound : probe.cost ≤ k
  same : ∀ h ψ, probe.reference (keep (probe.layer (msg h)).marked ψ) =
    change h (keep (probe.layer (msg h)).marked ψ)

variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k : ℕ}

def row (v : State (Y × I)) (y : Y) : State I := WithLp.toLp 2 fun i => v (y,i)

theorem row_act (u : Y → Unitary I) (v : State (Y × I)) (y : Y) :
    row (act u v) y = u y (row v y) := rfl

def unionEvent (E : Y → Finset I) : Finset (Y × I) :=
  Finset.univ.filter fun z => z.2 ∈ E z.1

theorem mass_rows (v : State (Y × I)) (E : Y → Finset I) :
    QROM.acceptMass (unionEvent E) v = ∑ y, QROM.acceptMass (E y) (row v y) := by
  simp only [QROM.acceptMass, unionEvent, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter]
  simp [row]

namespace Line

def layer (p : Line I J M H msg k) (h : H) : Layer I :=
  ⟨p.probe.prepare, p.probe.reference, p.change h, (p.probe.layer (msg h)).marked, p.same h⟩

theorem ref (p : Line I J M H msg k) (h : H) :
    referenceOnly (p.layer h) = p.probe.layer (msg h) := rfl

def id : Line I J M H msg k where
  probe := ⟨LinearIsometryEquiv.refl ℂ _,LinearIsometryEquiv.refl ℂ _,fun _ => ∅,0,by simp⟩
  change _ := LinearIsometryEquiv.refl ℂ _
  bound := Nat.zero_le _
  same _ _ := rfl

def post (p : Line I J M H msg k) (V : Unitary I) : Line I J M H msg k where
  probe := { p.probe with reference := p.probe.reference.trans V }
  change h := (p.change h).trans V
  bound := p.bound
  same h v := congrArg (fun x => V x) (p.same h v)

def mergedProbe (p : Y → Line I J M H msg k) : Probe (Y × I) J M where
  prepare := act fun y => (p y).probe.prepare
  reference := act fun y => (p y).probe.reference
  candidates z := (p z.1).probe.candidates z.2
  cost := k
  bound z := ((p z.1).probe.bound z.2).trans (p z.1).bound

theorem row_keep (p : Y → Line I J M H msg k) (h : H) (v : State (Y × I)) (y : Y) :
    row (keep ((mergedProbe p).layer (msg h)).marked v) y =
      keep ((p y).probe.layer (msg h)).marked (row v y) := by
  ext i
  simp [row,keep,mergedProbe,Probe.layer]

def merge (p : Y → Line I J M H msg k) : Line (Y × I) J M H msg k where
  probe := mergedProbe p
  change h := act fun y => (p y).change h
  bound := le_rfl
  same := by
    intro h v
    ext ⟨y,i⟩
    change (p y).probe.reference (row (keep ((mergedProbe p).layer (msg h)).marked v) y) i =
      (p y).change h (row (keep ((mergedProbe p).layer (msg h)).marked v) y) i
    rw [row_keep, (p y).same]

def step (p : Line I J M H msg k) (h : H) (ψ : State I) := p.change h (p.probe.prepare ψ)

theorem row_merge (p : Y → Line I J M H msg k) (h : H) (ψ : State (Y × I)) (y : Y) :
    row ((merge p).step h ψ) y = (p y).step h (row ψ y) := rfl

def steps (p : Fin q → Line I J M H msg k) (h : H) (ψ : State I) :=
  run true (List.ofFn fun i => (p i).layer h) ψ

theorem steps_succ (p : Fin (q+1) → Line I J M H msg k) (h : H) (ψ : State I) :
    steps p h ψ = steps (fun i : Fin q => p i.succ) h ((p 0).step h ψ) := by
  rw [steps,List.ofFn_succ,run]
  rfl

theorem steps_zero (p : Fin 0 → Line I J M H msg k) (h : H) (ψ : State I) :
    steps p h ψ = ψ := by simp [steps,run]

theorem steps_id (h : H) (ψ : State I) :
    steps (fun _ : Fin q => (id : Line I J M H msg k)) h ψ = ψ := by
  induction q with
  | zero => exact steps_zero .. 
  | succ q ih => rw [steps_succ]; exact ih

theorem row_steps (p : Y → Fin q → Line I J M H msg k) (h : H)
    (v : State (Y × I)) (y : Y) :
    row (steps (fun i => merge fun a => p a i) h v) y = steps (p y) h (row v y) := by
  induction q generalizing v with
  | zero => rw [steps_zero,steps_zero]
  | succ q ih =>
    rw [steps_succ,steps_succ]
    exact ih (fun a i => p a i.succ) _

end Line

structure Script (I J M H : Type) [Fintype I] (msg : H → J → M) (q k : ℕ) where
  first : Unitary I
  body : Fin q → Line I J M H msg k
  event : Finset I

namespace Script

def score (s : Script I J M H msg q k) (h : H) (v : State I) :=
  QROM.acceptMass s.event (Line.steps s.body h (s.first v))

def finish (e : Finset I) : Script I J M H msg q k :=
  ⟨LinearIsometryEquiv.refl ℂ _, fun _ => Line.id, e⟩

def applyGate (U : Unitary I) (s : Script I J M H msg q k) : Script I J M H msg q k :=
  { s with first := U.trans s.first }

def cons (p : Line I J M H msg k) (s : Script I J M H msg q k) : Script I J M H msg (q+1) k :=
  ⟨LinearIsometryEquiv.refl ℂ _, Fin.cases (p.post s.first) s.body,s.event⟩

def merge (s : Y → Script I J M H msg q k) : Script (Y × I) J M H msg q k :=
  ⟨act fun y => (s y).first, fun i => Line.merge (fun y => (s y).body i),unionEvent (fun y => (s y).event)⟩

theorem finish_score (e : Finset I) (h : H) (v : State I) :
    (finish e : Script I J M H msg q k).score h v = QROM.acceptMass e v := by
  rw [score,finish,Line.steps_id]; rfl

theorem gate_score (U : Unitary I) (s : Script I J M H msg q k) (h : H) (v : State I) :
    (s.applyGate U).score h v = s.score h (U v) := rfl

theorem cons_score (p : Line I J M H msg k) (s : Script I J M H msg q k)
    (h : H) (v : State I) :
    (cons p s).score h v = s.score h (p.step h v) := by
  rw [score,cons,Line.steps_succ]
  simp only [Fin.cases_succ,Fin.cases_zero]
  rfl

theorem merge_score (s : Y → Script I J M H msg q k) (h : H) (v : State (Y × I)) :
    (merge s).score h v = ∑ y, (s y).score h (row v y) := by
  rw [score,merge,mass_rows]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (QROM.acceptMass (s y).event)
    (Line.row_steps (fun a => (s a).body) h (act (fun a => (s a).first) v) y)

end Script
end
end Frodo.Security.QuantumPuncture.Rewind.Control
