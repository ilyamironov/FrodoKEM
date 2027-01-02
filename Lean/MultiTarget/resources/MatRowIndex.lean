import MatRowAddress

/-! Wire order in the cached input from most to least significant index
is user, row, column, bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500
variable {p : Profile} {u : ℕ}

def position (p : Profile) (i : Fin u) (j k : Fin p.n) (l : Fin p.d) :
    Fin (u*(p.n*(p.n*p.d))) :=
  finProdFinEquiv (i,finProdFinEquiv (j,finProdFinEquiv (k,l)))

theorem encodeCache_at (a : Fin u → Matrix p) (i : Fin u)
    (j k : Fin p.n) (l : Fin p.d) :
    encodeCache p u a (position p i j k l) = coefficient p.d (a i j k) l := by
  simp only [encodeCache,bankCode,position,Equiv.trans_apply,Equiv.arrowCongr_apply,
    Function.comp_apply,Function.uncurry,Equiv.symm_apply_apply,Equiv.refl_apply,Equiv.curry_symm_apply]
  change rowCode p.d p.n
    (a i (finProdFinEquiv.symm (finProdFinEquiv (j,finProdFinEquiv (k,l)))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (j,finProdFinEquiv (k,l)))).2 = _
  rw [Equiv.symm_apply_apply]
  exact rowCode_get (a i j) k l

theorem fill_bit (A : Oracle p) (pk : Fin u → Pub p) (i : Fin u)
    (j k : Fin p.n) (l : Fin p.d) :
    encodeCache p u ((Port.fill A pk).perm (Port.blank p,empty p u)).2 (position p i j k l) =
      (BitVec.ofFin (A (pk i).seedA j k)).getLsbD l.val := by
  rw [Port.fill_clean,encodeCache_at]
  rfl

theorem shared_generator (base : Ietf.Primitives) (T : Table p) :
    ofBase p (primitives p base T) = ofBase p base := by
  funext s
  rw [ofBase,ofBase,Figure5Expansion.matrix]

theorem fill_encrypt (base : Ietf.Primitives) (T : Table p) (pk : Fin u → Pub p) (i : Fin u) :
    encrypt (((Port.fill (ofBase p base) pk).perm (Port.blank p,empty p u)).2 i) T (pk i) =
      (pke p (primitives p base T)).encrypt (pk i) := by
  rw [Port.fill_clean]
  exact encrypt_ofBase T (pk i) base

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
