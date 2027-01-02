import SecurityProofs.Quantum.Qrom

/-! Allocate a separate address and XOR target for each query. The
permutation for the selected port passes every other port through. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Loader
open QROM
open scoped Classical
noncomputable section
variable {X I K : Type} {w : ℕ}

abbrev Bank (X : Type) (w : ℕ) := X → X × Word w
abbrev Rest (X K : Type) (w : ℕ) (x : X) := ({a // a ≠ x} → X × Word w) × K

def port [DecidableEq X] (e : I ≃ Bank X w × K) (x : X) :
    I ≃ Basis X (Rest X K w x) w :=
  e.trans (((Equiv.funSplitAt x _).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)))

def rows (f : X → Word w) (s : Finset X) : Bank X w :=
  fun a => (a, if a ∈ s then f a else fun _ => false)

def vector {I : Type} (i : I) : EuclideanSpace ℂ I :=
  EuclideanSpace.single i 1

theorem read_one [Fintype I] [DecidableEq X] (e : I ≃ Bank X w × K)
    (f : X → Word w) (s : Finset X) (x : X) (fresh : x ∉ s) (k : K)
    (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (ok : ∀ ψ a y h, U ψ ((port e x).symm (a,y,h)) =
      ψ ((port e x).symm (a,wordXor y (f a),h))) :
    U (vector (e.symm (rows f s,k))) = vector (e.symm (rows f (insert x s),k)) := by
  let P := port e x
  let σ := xorPerm (W:=Rest X K w x) f
  have hit : σ (P (e.symm (rows f s,k))) = P (e.symm (rows f (insert x s),k)) := by
    simp only [P,port,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,
      Equiv.prodAssoc_apply]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext j
      simp [σ,xorPerm,wordXor,rows,fresh]
    · funext a
      simp [σ,xorPerm,rows,a.property]
  ext i
  obtain ⟨⟨a,y,h⟩,rfl⟩ := P.symm.surjective i
  rw [ok]
  have eq : P.symm (a,wordXor y (f a),h) = e.symm (rows f s,k) ↔
      P.symm (a,y,h) = e.symm (rows f (insert x s),k) := by
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq,←hit]
    exact σ.apply_eq_iff_eq.symm.trans (by simp [σ,xorPerm])
  dsimp only [P] at eq ⊢
  simp [vector, eq]
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Loader
