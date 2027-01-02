import ControlCompile
import DirectCarrier

/-! On clean input, a reference tree can be read using only the actual
binary tags. Other arms still enter the proof for the padded probes. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open QuantumPuncture.Rewind Control
variable {X K I Y : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype K] {d n q k : ℕ}
variable {J M H : Type} {msg : H → J → M}

variable (e : X ↪ I) (tag : Bool ↪ Y)

def recordLabel : (d : ℕ) → LogBits d → X → Space I Y d
  | 0, _, x => e x
  | d+1, h, x => (tag (h 0),recordLabel d (fun i => h i.succ) x)

def records (d : ℕ) : LogBits d × X ↪ Space I Y d where
  toFun v := recordLabel e tag d v.1 v.2
  inj' := by
    have aux (r : ℕ) (h k : LogBits r) (x y : X)
        (eq : recordLabel e tag r h x = recordLabel e tag r k y) : h = k ∧ x = y := by
      induction r with
      | zero => exact ⟨Subsingleton.elim _ _,e.injective eq⟩
      | succ r ih =>
        rw [recordLabel,recordLabel] at eq
        obtain ⟨a,b⟩ := Prod.mk.inj eq
        obtain ⟨tail,rfl⟩ := ih _ _ b
        refine ⟨?_,rfl⟩
        funext j
        cases j using Fin.cases with
        | zero => exact tag.injective a
        | succ j => exact congrFun tail j
    intro i j h
    exact Prod.ext (aux _ _ _ _ _ h).1 (aux _ _ _ _ _ h).2

local notation "T" => Tree I J M Y H msg

def Quiet : T → Prop
  | .done _ => True
  | .gate _ t => Quiet t
  | .split _ a => ∀ y, Quiet (a y)
  | .probe _ _ _ _ => False

def Inactive (p : Probe I J M) : Prop :=
  (∀ v, p.prepare v = v) ∧ (∀ v, p.reference v = v) ∧ ∀ i, p.candidates i = ∅

theorem inactive (t : T) (qu : Quiet t) (z : Y) (fit : t.Fits d q k) (i : Fin q) :
    Inactive ((build z t d q k fit).body i).probe := by
  induction t generalizing d with
  | done => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | probe => exact False.elim qu
  | gate U t ih =>
    simp only [build,Script.applyGate]
    exact ih qu fit
  | split f a ih =>
    cases d with
    | zero => exact False.elim ((Nat.lt_irrefl _) fit.1)
    | succ d =>
      rw [build]
      have h (y : Y) := ih y (qu y) (d:=d) (fit.2 y)
      let p := fun y => (build z (a y) d q k (fit.2 y)).body i
      refine ⟨?_,?_,fun x => (h x.1).2.2 x.2⟩
      · intro v
        ext ⟨y,x⟩
        change (p y).probe.prepare (row v y) x = _
        exact congrArg (fun r : State (Space I Y d) => r x) ((h y).1 (row v y))
      · intro v
        ext ⟨y,x⟩
        change (p y).probe.reference (row v y) x = _
        exact congrArg (fun r : State (Space I Y d) => r x) ((h y).2.1 (row v y))

variable (P : X → Prop)

structure Matches (t : T) (a : Paths X d) : Prop where
  event : ∀ {q k} (fit : t.Fits d q k) (z : Y) h x,
    recordLabel e tag d h x ∈ (build z t d q k fit).event ↔ P x
  beginAt : ∀ {q k} (fit : t.Fits d q k) (z : Y) (s : State X) (v : State I),
    (∀ i, v (e i) = s i) → ∀ h x,
    (build z t d q k fit).first (blank z v d) (recordLabel e tag d h x) = a.output s h x

theorem final (E : Finset I) (ok : ∀ i, e i ∈ E ↔ P i) :
    Matches (msg:=msg) e tag P (.done E) (Paths.stop X) :=
  ⟨fun _ _ _ i => ok i, fun _ _ _ _ h _ i => h i⟩

variable {e tag P}

theorem Matches.gate {t : T} {a : Paths X d} {U : Unitary X} {V : Unitary I}
    (ok : Matches e tag P t a) (u : Along e U V) :
    Matches e tag P (.gate V t) (a.step U) := by
  constructor
  · intro q k fit z h x
    rw [build]
    exact ok.event fit z h x
  · intro q k fit z s v vs h x
    simp only [build,Script.applyGate,LinearIsometryEquiv.trans_apply,blank_gate]
    exact ok.beginAt fit z _ _ (u s v vs) h x

private theorem joined {Z : Type} [Fintype Z] (s : Y → Finset Z) (b : Y) (x : Z) :
    (b,x) ∈ unionEvent s ↔ x ∈ s b := by simp [unionEvent]

theorem Matches.sample {f : X → Bool} {g : I → Y} {a : Bool → Paths X d}
    {t : Y → T} (ok : ∀ b, Matches e tag P (t (tag b)) (a b))
    (sense : ∀ x, g (e x) = tag (f x)) :
    Matches e tag P (.split g t) (Paths.split f a) := by
  constructor
  · intro q k fit z h x
    rw [build,recordLabel]
    simp only [Script.applyGate,Script.merge]
    refine (joined _ (tag (h 0)) (recordLabel e tag d (fun i => h i.succ) x)).trans ?_
    exact (ok (h 0)).event (fit.2 _) z (fun i => h i.succ) x
  · intro q k fit z s v vs h x
    rw [build,recordLabel]
    change (build z (t (tag (h 0))) d q k (fit.2 _)).first
      (row (record z g d (blank z v (d+1))) (tag (h 0))) _ = _
    rw [blank_succ,record_row]
    apply (ok (h 0)).beginAt (fit.2 _) z (Paths.part f (h 0) s) (cut g (tag (h 0)) v) _ _ x
    intro i
    simp [cut,Paths.part,sense,vs,tag.injective.eq_iff]

end
end Frodo.Security.SeedOnly.UniformGate.Direct
