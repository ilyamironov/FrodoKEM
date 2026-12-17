import Selector.Multiplex

/-!
Realize measured, adaptive query prefixes by a single fixed-length circuit.
Each measurement writes a label to an unused register and the subcircuits
run on orthogonal blocks. They may have different workspace dimensions.
The same query cap applies to the entire direct sum.
-/
namespace Frodo.Security.SeedOnly.Wire
open QuantumPuncture GHSFrodo.Reprogram
open GHS25.Selector
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {I J X V : Type} [Fintype I] [Fintype J]

namespace Measured

private structure Register where
  space : Type
  [finite : Fintype space]
  start : space

attribute [instance] Register.finite

private def fresh (R : Register) (v : State I) : State (R.space × I) :=
  (WithLp.equiv 2 _).symm fun p => if p.1 = R.start then v p.2 else 0

private theorem fresh_norm (R : Register) (v : State I) : ‖fresh R v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single R.start]
  · simp [fresh]
  · intro j _ ne
    simp [fresh,ne]
  · simp

private theorem fresh_step (R : Register) (v : State I) (U : Unitary I) :
    Multiplex.block (fun _ : R.space => U) (fresh R v) = fresh R (U v) := by
  apply Multiplex.rows_ext
  intro j
  rw [Multiplex.row_block]
  have atRow (w : State I) : Multiplex.row (fresh R w) j =
      if j = R.start then w else 0 := by
    ext i
    by_cases hj : j = R.start <;> simp [Multiplex.row,fresh,hj]
  rw [atRow,atRow]
  split <;> simp

def part (a : I → J) (v : State I) (j : J) : State I :=
  (WithLp.equiv 2 _).symm fun i => if a i = j then v i else 0

section Blocks

variable (R : J → Register)

private abbrev Label := Σ j, (R j).space
private abbrev Fiber (j : J) := (R j).space × I

private def reshape : Label R × I ≃ Σ j, Fiber (I:=I) R j where
  toFun p := ⟨p.1.1,p.1.2,p.2⟩
  invFun p := (⟨p.1,p.2.1⟩,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def split (U : ∀ j, Unitary (Fiber (I:=I) R j)) : Unitary (Label R × I) :=
  let rows := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (reshape (I:=I) R)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun j (_ : Fiber (I:=I) R j) => ℂ))
  (rows.trans (LinearIsometryEquiv.piLpCongrRight 2 U)).trans rows.symm

private def sectionAt (v : State (Label R × I)) (j : J) : State (Fiber (I:=I) R j) :=
  (WithLp.equiv 2 _).symm fun p => v (⟨j,p.1⟩,p.2)

private theorem split_at (U : ∀ j, Unitary (Fiber (I:=I) R j))
    (v : State (Label R × I)) (j : J) :
    sectionAt R (split R U v) j = U j (sectionAt R v j) := by ext; rfl

private theorem section_ext {v w : State (Label R × I)}
    (h : ∀ j, sectionAt R v j = sectionAt R w j) : v = w := by
  ext ⟨⟨j,k⟩,i⟩
  exact congrArg (fun u : State (Fiber (I:=I) R j) => u (k,i)) (h j)

private theorem split_trans (U G : ∀ j, Unitary (Fiber (I:=I) R j)) :
    (split R U).trans (split R G) = split R (fun j => (U j).trans (G j)) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply section_ext
  intro j
  simp only [LinearIsometryEquiv.trans_apply,split_at]

private theorem split_local (G : ∀ j, (X → V) → Unitary (Fiber (I:=I) R j))
    (a : ∀ j, Fiber (I:=I) R j → X) (h : ∀ j, Multiplex.localAt (G j) (a j)) :
    Multiplex.localAt (fun T => split R (fun j => G j T))
      (fun p => a p.1.1 (p.1.2,p.2)) := by
  intro T T' ψ eq
  apply section_ext
  intro j
  rw [split_at,split_at]
  exact h j T T' (sectionAt R ψ j) (fun p ne => eq (⟨j,p.1⟩,p.2) ne)

private theorem split_calls {q : ℕ} (G : ∀ j, (X → V) → Unitary (Fiber (I:=I) R j))
    (h : ∀ j, Calls (G j) q) :
    Calls (fun T => split R (fun j => G j T)) q := by
  induction q generalizing G with
  | zero =>
    choose U eq using fun j => Multiplex.Calls.zero (h j)
    simp_rw [eq]
    exact Calls.fixed (split R U)
  | succ n ih =>
    choose A B a ha loc eq using fun j => Multiplex.Calls.succ (h j)
    have t := Calls.step (ih A ha) _ _ (split_local R B a loc)
    simp_rw [split_trans] at t
    simp_rw [eq]
    exact t

private def record (a : I → J) (z : Label R) : Unitary (Label R × I) :=
  let swap (p : Label R × I) :=
    (Equiv.swap z (⟨a p.2,(R (a p.2)).start⟩ : Label R) p.1,p.2)
  have inv : Function.Involutive swap := by
    intro p
    simp [swap]
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (⟨swap,swap,inv,inv⟩ : Label R × I ≃ _)

private abbrev sumRegister (z : Label R) : Register := { space := Label R, start := z }

private theorem record_at (a : I → J) (z : Label R) (v : State I) (j : J) :
    sectionAt R (record R a z (fresh (sumRegister R z) v)) j =
      fresh (R j) (part a v j) := by
  ext ⟨k,i⟩
  let r : Label R := ⟨a i,(R (a i)).start⟩
  simp only [sectionAt,record,fresh,part,WithLp.equiv_symm_apply,PiLp.toLp_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft',Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  change (if Equiv.swap z r (⟨j,k⟩ : Label R) = z then v i else 0) =
    (if k = (R j).start then (if a i = j then v i else 0) else 0)
  have key : Equiv.swap z r (⟨j,k⟩ : Label R) = z ↔ (⟨j,k⟩ : Label R) = r := by
    rw [← Equiv.eq_symm_apply]
    simp
  rw [if_congr key rfl rfl]
  by_cases same : a i = j
  · subst j
    simp [r]
  · have ne : (⟨j,k⟩ : Label R) ≠ r := fun he => same (congrArg Sigma.fst he).symm
    simp [ne,same]

private def unionEvent (E : ∀ j, Finset (Fiber (I:=I) R j)) : Finset (Label R × I) :=
  Finset.univ.filter fun p => (p.1.2,p.2) ∈ E p.1.1

private theorem union_mass (E : ∀ j, Finset (Fiber (I:=I) R j))
    (v : State (Label R × I)) :
    QROM.acceptMass (unionEvent R E) v =
      ∑ j, QROM.acceptMass (E j) (sectionAt R v j) := by
  simp only [QROM.acceptMass,unionEvent,Finset.sum_filter,Fintype.sum_prod_type,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fintype.sum_prod_type (fun p : Fiber (I:=I) R j =>
    if p ∈ E j then ‖v (⟨j,p.1⟩,p.2)‖^2 else 0),← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

end Blocks
end Measured

open Measured in
/-- One circuit works for every table and every initial amplitude vector.
This stronger induction invariant permits unnormalized measurement branches. -/
def Measured (q : ℕ) (f : (X → V) → State I → ℝ) : Prop :=
  ∃ (R : Register) (G : (X → V) → Unitary (R.space × I)) (E : Finset (R.space × I)),
    Calls G q ∧ ∀ T v, f T v = QROM.acceptMass E (G T (fresh R v))

namespace Measured

variable {q : ℕ} {f : (X → V) → State I → ℝ}

theorem realized [Nonempty X] (h : Measured q f) (ψ : State I) (unit : ‖ψ‖ = 1) :
    Realized (fun T => f T ψ) q := by
  obtain ⟨R,G,E,call,eq⟩ := h
  simp_rw [eq]
  exact call.realized _ ((fresh_norm R ψ).trans unit) E

theorem stop [Nonempty X] (E : Finset I) :
    Measured q (fun (_ : X → V) ψ => QROM.acceptMass E ψ) := by
  let R : Register := { space := Unit, start := () }
  refine ⟨R,fun _ => LinearIsometryEquiv.refl ℂ _,{R.start} ×ˢ E,
    Multiplex.Calls.pad (.fixed _) (Nat.zero_le q),?_⟩
  intro T v
  simp [QROM.acceptMass,fresh]

theorem gate (U : Unitary I) (h : Measured q f) :
    Measured q (fun T ψ => f T (U ψ)) := by
  obtain ⟨R,G,E,call,eq⟩ := h
  let A := Multiplex.block (fun _ : R.space => U)
  refine ⟨R,fun T => A.trans (G T),E,?_,?_⟩
  · simpa only [zero_add] using (Calls.fixed (X:=X) (V:=V) A).trans call
  · intro T v
    simp only [A,eq,LinearIsometryEquiv.trans_apply,fresh_step]

theorem query (G : (X → V) → Unitary I) (addr : I → X)
    (locality : Multiplex.localAt G addr) (h : Measured q f) :
    Measured (q+1) (fun T ψ => f T (G T ψ)) := by
  obtain ⟨R,U,E,call,eq⟩ := h
  let A := fun T => Multiplex.block (fun _ : R.space => G T)
  have one : Calls A 1 := by
    apply Multiplex.Calls.mux (fun _ : R.space => G)
    intro j
    exact (Calls.fixed (LinearIsometryEquiv.refl ℂ _)).step G addr locality
  refine ⟨R,fun T => (A T).trans (U T),E,?_,?_⟩
  · rw [Nat.add_comm]
    exact one.trans call
  · intro T v
    simp only [A,eq,LinearIsometryEquiv.trans_apply,fresh_step]

theorem branch [Nonempty J] (a : I → J) (g : J → (X → V) → State I → ℝ)
    (h : ∀ j, Measured q (g j)) :
    Measured q (fun T ψ => ∑ j, g j T (part a ψ j)) := by
  unfold Measured at h
  choose R G E call eq using h
  let z : Label R := ⟨Classical.arbitrary J,(R (Classical.arbitrary J)).start⟩
  refine ⟨sumRegister R z,fun T => (record R a z).trans (split R (fun j => G j T)),
    unionEvent R E,?_,?_⟩
  · simpa only [zero_add] using
      (Calls.fixed (X:=X) (V:=V) (record R a z)).trans (split_calls R G call)
  · intro T v
    simp only [eq,LinearIsometryEquiv.trans_apply,union_mass,split_at,record_at]

end Measured
end
end Frodo.Security.SeedOnly.Wire
