import SecurityProofs.GHSFrodo.QueryPlan

/-!
A persistent, coherent classical label permits multiplexing individual
query schedules, with storage for the original label. All branches may
have different address maps and make their calls at different times.
Queries in shorter schedules are padded with identity gates. This theorem
is about query counts and makes no claim about the number of local gates.
-/
namespace GHS25.Selector.Multiplex
open scoped Classical
noncomputable section

abbrev State (I : Type) [Fintype I] := EuclideanSpace ℂ I
abbrev Unitary (I : Type) [Fintype I] := State I ≃ₗᵢ[ℂ] State I

variable {X V J I : Type} [Fintype J] [Fintype I]

def localAt (G : (X → V) → Unitary I) (addr : I → X) : Prop :=
  ∀ T T' (ψ : State I), (∀ j, ψ j ≠ 0 → T (addr j) = T' (addr j)) → G T ψ = G T' ψ

/-- Share the reversible query calculus with the GHS25 monitor. -/
abbrev Calls (U : (X → V) → Unitary I) (q : ℕ) : Prop :=
  Frodo.Security.GHSFrodo.Reprogram.Calls U q

abbrev Reversible (U : (X → V) → Unitary I) (q : ℕ) : Prop :=
  Frodo.Security.GHSFrodo.Reprogram.Reversible U q

namespace Calls
export Frodo.Security.GHSFrodo.Reprogram.Calls (fixed step rec recOn casesOn)
end Calls

-- Preserve the selector projections so field notation still returns
-- Multiplex.Calls and clients can write h.forward.pad.
namespace Reversible
export Frodo.Security.GHSFrodo.Reprogram.Reversible (mk rec recOn casesOn)

theorem forward {U : (X → V) → Unitary I} {q : ℕ} (h : Reversible U q) : Calls U q :=
  Frodo.Security.GHSFrodo.Reprogram.Reversible.forward h

theorem backward {U : (X → V) → Unitary I} {q : ℕ} (h : Reversible U q) :
    Calls (fun T => (U T).symm) q :=
  Frodo.Security.GHSFrodo.Reprogram.Reversible.backward h

end Reversible

/-- A direct sum of unitaries indexed by an untouched record. -/
def block (U : J → Unitary I) : Unitary (J × I) :=
  let rows := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.sigmaEquivProd J I).symm).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : J) (_ : I) => ℂ))
  (rows.trans (LinearIsometryEquiv.piLpCongrRight 2 U)).trans rows.symm

def row (ψ : State (J × I)) (j : J) : State I :=
  (WithLp.equiv 2 _).symm fun i => ψ (j,i)

theorem row_block (U : J → Unitary I) (ψ : State (J × I)) (j : J) :
    row (block U ψ) j = U j (row ψ j) := by ext; rfl

theorem row_block_symm (U : J → Unitary I) (ψ : State (J × I)) (j : J) :
    row ((block U).symm ψ) j = (U j).symm (row ψ j) := by ext; rfl

theorem rows_ext {ψ φ : State (J × I)} (h : ∀ j, row ψ j = row φ j) : ψ = φ := by
  ext ⟨j,i⟩
  exact congrArg (fun v : State I => v i) (h j)

theorem block_symm (U : J → Unitary I) :
    (block U).symm = block (fun j => (U j).symm) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  exact rows_ext fun j => by rw [row_block_symm, row_block]

theorem block_trans (U G : J → Unitary I) :
    (block U).trans (block G) = block (fun j => (U j).trans (G j)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  exact rows_ext fun j => by
    simp only [LinearIsometryEquiv.trans_apply, row_block]

theorem block_local (G : J → (X → V) → Unitary I) (addr : J → I → X)
    (h : ∀ j, localAt (G j) (addr j)) :
    localAt (fun T => block (fun j => G j T)) (fun p => addr p.1 p.2) := by
  intro T T' ψ eq
  apply rows_ext
  intro j
  rw [row_block, row_block]
  exact h j T T' (row ψ j) (fun i ne => eq (j,i) ne)

variable {U : (X → V) → Unitary I} {q k : ℕ}

theorem Calls.pad [Nonempty X] (h : Calls U q) (le : q ≤ k) : Calls U k := by
  induction le with
  | refl => exact h
  | step _ ih =>
    have e : (fun T => (U T).trans (LinearIsometryEquiv.refl ℂ _)) = U := by
      funext T
      apply LinearIsometryEquiv.ext
      intro ψ
      rfl
    exact e ▸ (Calls.step ih (fun _ => LinearIsometryEquiv.refl ℂ _)
      (fun _ => Classical.arbitrary X) (fun _ _ _ _ => rfl))

theorem Calls.zero (h : Calls U 0) : ∃ F, U = (fun _ => F) := by
  cases h with
  | fixed F => exact ⟨F, rfl⟩

theorem Calls.succ (h : Calls U (q+1)) :
    ∃ A G addr, Calls A q ∧ localAt G addr ∧ U = (fun T => (A T).trans (G T)) := by
  cases h with
  | step prev G addr loc => exact ⟨_,G,addr,prev,loc,rfl⟩

theorem Calls.mux (F : J → (X → V) → Unitary I) (h : ∀ j, Calls (F j) q) :
    Calls (fun T => block (fun j => F j T)) q := by
  induction q generalizing F with
  | zero =>
    choose A eq using fun j => (h j).zero
    simp_rw [eq]
    exact Calls.fixed (block A)
  | succ n ih =>
    choose A G addr ha loc eq using fun j => (h j).succ
    have z := Calls.step (ih A ha) _ _ (block_local G addr loc)
    simp_rw [block_trans] at z
    simp_rw [eq]
    exact z

theorem Reversible.mux [Nonempty X] (F : J → (X → V) → Unitary I) (budget : J → ℕ)
    (h : ∀ j, Reversible (F j) (budget j)) (le : ∀ j, budget j ≤ q) :
    Reversible (fun T => block (fun j => F j T)) q := by
  constructor
  · exact Calls.mux F (fun j => (h j).forward.pad (le j))
  · simp_rw [block_symm]
    exact Calls.mux (fun j T => (F j T).symm) (fun j => (h j).backward.pad (le j))

end
end GHS25.Selector.Multiplex
