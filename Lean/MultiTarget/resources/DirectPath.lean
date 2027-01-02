import MatHeaderAlong
import Mathlib.Data.Fintype.Pi

/-! Binary observations with feedback. The path space is used only
to specify amplitudes. Hardware stores one bit for each observation. -/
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

variable {X K I Y : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype K] {d n q k : ℕ}

abbrev LogBits (d : ℕ) := Fin d → Bool

structure Paths (X : Type) [Fintype X] (d : ℕ) where
  output : State X → LogBits d → State X
  mass : ∀ s, ∑ h, ‖output s h‖ ^ 2 = ‖s‖ ^ 2

namespace Paths
def stop (X : Type) [Fintype X] : Paths X 0 :=
  ⟨fun s _ => s, by intro s; simp⟩

def step (U : Unitary X) (t : Paths X d) : Paths X d where
  output s := t.output (U s)
  mass s := (t.mass _).trans (by rw [LinearIsometryEquiv.norm_map])

def part (f : X → Bool) (b : Bool) (s : State X) : State X :=
  WithLp.toLp 2 (fun i => if f i = b then s i else 0)

theorem partition (f : X → Bool) (s : State X) :
    ∑ b, ‖part f b s‖^2 = ‖s‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2 (fun _ : X => ℂ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : f i <;> simp [part,hi]

def split (f : X → Bool) (t : Bool → Paths X d) : Paths X (d+1) where
  output s h := (t (h 0)).output (part f (h 0) s) (fun i => h i.succ)
  mass s := by
    let e : Bool × LogBits d ≃ LogBits (d+1) :=
      ⟨fun v => Fin.cons v.1 v.2, fun v => (v 0, fun i => v i.succ),
        by intro i; simp, by intro v; funext i; cases i using Fin.cases <;> simp⟩
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    simp_rw [Paths.mass]
    exact partition f s

def vector (t : Paths X d) (s : State X) : State (LogBits d × X) :=
  WithLp.toLp 2 (fun z => t.output s z.1 z.2)

theorem norm_vector (t : Paths X d) (s : State X) : ‖t.vector s‖ = ‖s‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : LogBits d × X => ℂ), Fintype.sum_prod_type, ← t.mass]
  exact Finset.sum_congr rfl (fun h _ => (PiLp.norm_sq_eq_of_L2 (fun _ : X => ℂ) (t.output s h)).symm)

def Computes (e : LogBits d → X → K) (a : Paths X d) (V : Unitary K) : Prop :=
  ∀ (s : State X) (v : State K), (∀ h x, v (e h x) =
    if h = fun _ => false then s x else 0) → ∀ h x, V v (e h x) = a.output s h x

theorem plain (e : LogBits 0 → X → K) :
    Computes e (stop X) (LinearIsometryEquiv.refl ℂ _) := by
  intro s v hv h x
  exact (hv h x).trans (ite_eq_left (Subsingleton.elim _ _))

theorem before {e : LogBits d → X → K} {t : Paths X d} {U : Unitary X} {V W : Unitary K}
    (a : ∀ h, Along (e h) U V) (b : Computes e t W) :
    Computes e (step U t) (V.trans W) := by
  intro s v hv h x
  apply b (U s) (V v) _ h x
  intro i y
  by_cases hi : i = fun _ => false
  · rw [ite_eq_left hi]
    exact a i s v (fun z => (hv i z).trans (ite_eq_left hi)) y
  · rw [ite_eq_right hi]
    exact (a i 0 v (fun z => (hv i z).trans (ite_eq_right hi)) y).trans (by rw [map_zero];rfl)

theorem copy {e : LogBits (d+1) → X → K} {t : Bool → Paths X d}
    (f : X → Bool) {V W : Unitary K}
    (a : ∀ (v : State K) b h x, V v (e (Fin.cons b h) x) =
      v (e (Fin.cons (b ^^ f x) h) x))
    (c : ∀ b, Computes (fun h => e (Fin.cons b h)) (t b) W) :
    Computes e (split f t) (V.trans W) := by
  have nil (b : Bool) (h : LogBits d) :
      (Fin.cons b h : LogBits (d+1)) = (fun _ => false) ↔ b = false ∧ h = fun _ => false := by
    constructor
    · intro eq
      exact ⟨by simpa using congrFun eq 0,by funext i; simpa using congrFun eq i.succ⟩
    · rintro ⟨rfl,rfl⟩; funext i; cases i using Fin.cases <;> simp
  intro s v hv h x
  have eq : h = Fin.cons (h 0) (fun i => h i.succ) := by
    funext i; cases i using Fin.cases <;> simp
  rw [eq]
  simp only [split,Fin.cons_zero,Fin.cons_succ,LinearIsometryEquiv.trans_apply]
  apply c (h 0) (part f (h 0) s) (V v) _ _ x
  intro u i
  simp only [a,hv,nil]
  cases h 0 <;> cases hi : f i <;> simp [part,hi]

end Paths
end
end Frodo.Security.SeedOnly.UniformGate.Direct
