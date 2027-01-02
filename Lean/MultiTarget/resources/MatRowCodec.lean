import Mathlib.Logic.Equiv.Fin.Basic

/-! Row serialization in increasing column order with low bits first.
The linear index of bit k in column j is j*d+k. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
variable {n d : ℕ}

def coefficient (d : ℕ) : Fin (2^d) ≃ (Fin d → Bool) where
  toFun x j := (BitVec.ofFin x).getLsbD j.val
  invFun b := ((BitVec.ofBoolListLE (List.ofFn b)).cast (List.length_ofFn)).toFin
  left_inv x := by
    apply BitVec.toFin_inj.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro j h
    simp only [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [h]
  right_inv b := by
    funext j
    simp only [BitVec.ofFin_toFin,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD]
    simp

theorem coefficient_xor (x y : Fin (2^d)) (k : Fin d) :
    coefficient d (x ^^^ y) k = (coefficient d x k ^^ coefficient d y k) := by
  have e : BitVec.ofFin (x ^^^ y) = BitVec.ofFin x ^^^ BitVec.ofFin y := by
    apply BitVec.toFin_inj.mp
    simp
  change (BitVec.ofFin (x ^^^ y)).getLsbD k.val = _
  rw [e,BitVec.getLsbD_xor]
  rfl

def rowCode (d n : ℕ) : (Fin n → Fin (2^d)) ≃ (Fin (n*d) → Bool) :=
  ((Equiv.piCongrRight fun _ => coefficient d).trans (Equiv.curry _ _ _).symm).trans
    (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

theorem rowCode_get (x : Fin n → Fin (2^d)) (j : Fin n) (k : Fin d) :
    rowCode d n x (finProdFinEquiv (j,k)) = coefficient d (x j) k := by
  change coefficient d (x (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 = _
  rw [Equiv.symm_apply_apply]

theorem rowCode_xor (x y : Fin n → Fin (2^d)) :
    rowCode d n (fun j => x j ^^^ y j) =
      (fun k => rowCode d n x k ^^ rowCode d n y k) := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [rowCode_get,rowCode_get,rowCode_get,coefficient_xor]

theorem rowCode_zero (d n : ℕ) :
    rowCode d n (fun _ => 0) = fun _ => false := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [rowCode_get]
  simp [coefficient]

end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
