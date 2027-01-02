import MatRowPort
import QMatrixBank

/-! Fill a bank of matrices by one row request per user per row.
The public seeds and row numbers are routed as fixed addresses. The
address port and the service's own workspace are outside the bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo.Algebraic Arithmetic
open scoped Classical
noncomputable section
variable {X : Type} {u d n : ℕ}

abbrev Bank (u d n : ℕ) := Fin u → Mat d n n

/-- The destination row is the service's response register. -/
def readRow (A : Rows X d n) (x : X) (i : Fin n) (z : Fin n → Residue d) :=
  (rowCode d n).symm (perm A Unit ((x,i),rowCode d n z,())).2.1

theorem readRow_apply (A : Rows X d n) (x : X) (i : Fin n) (z : Fin n → Residue d) :
    readRow A x i z = fun j => z j ^^^ A x i j := by
  rw [readRow, perm_apply, Equiv.symm_apply_apply]

def call (A : Rows X d n) (x : X) (i : Fin n) (price : ℕ) :
    Circuit (Unit × (Fin n → Residue d)) :=
  let f := fun a : Unit × (Fin n → Residue d) => (a.1,readRow A x i a.2)
  ⟨Function.Involutive.toPerm f (by
    intro a
    simp only [f, readRow_apply, Words.cancel]),price,0⟩

def cache (A : Rows X d n) (seeds : Fin u → X) (price : ℕ) :
    Circuit (Unit × Bank u d n) :=
  Circuit.bank u fun i => Circuit.bank n fun j => call A (seeds i) j price

theorem cache_apply (A : Rows X d n) (seeds : Fin u → X) (price : ℕ) (z : Bank u d n) :
    (cache A seeds price).perm ((),z) = ((),fun i => xorMat (z i) (A (seeds i))) := by
  refine Circuit.bank_apply _ _ _ _ fun i => Circuit.bank_apply _ _ _ _ fun j => ?_
  exact Prod.ext rfl (readRow_apply A (seeds i) j (z i j))

theorem cache_fill (A : Rows X d n) (seeds : Fin u → X) (price : ℕ) :
    (cache A seeds price).perm ((),fun _ _ _ => 0) = ((),fun i => A (seeds i)) := by
  erw [cache_apply]
  refine Prod.ext rfl ?_
  funext i j k
  exact Words.zeroXor _

theorem cache_involution (A : Rows X d n) (seeds : Fin u → X) (price : ℕ) :
    Function.Involutive (cache A seeds price).perm := by
  rintro ⟨⟨⟩,z⟩
  rw [cache_apply, cache_apply]
  refine Prod.ext rfl ?_
  funext i j k
  exact Words.cancel _ _

theorem cache_cost (A : Rows X d n) (seeds : Fin u → X) (price : ℕ) :
    (cache A seeds price).gates = u*(n*price) ∧ (cache A seeds price).aux ≤ 0 :=
  Circuit.bank_cost _ _ _ fun _ => Circuit.bank_cost _ _ _ fun _ => ⟨rfl,le_rfl⟩

/-- Store every row exactly once, without tags or padding. -/
def bankCode (u d n : ℕ) : Bank u d n ≃ (Fin (u*(n*(n*d))) → Bool) :=
  let join (a b : ℕ) : (Fin a → Fin b → Bool) ≃ (Fin (a*b) → Bool) :=
    (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))
  let m : Mat d n n ≃ (Fin (n*(n*d)) → Bool) :=
    (Equiv.piCongrRight fun _ => rowCode d n).trans (join n (n*d))
  (Equiv.piCongrRight fun _ => m).trans (join u (n*(n*d)))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
