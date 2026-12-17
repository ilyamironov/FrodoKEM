import SecurityProofs.Shared.SHAKEMatrix

/-!
A uniform Frodo matrix and independent high bits produce a uniform raw
SHAKE row table. The factorization is a bijection of the *whole* table.
This permits public coherent access as well as repeated matrix seeds.
-/
namespace Frodo.Security.SHAKEMatrix
open Frodo.KEM (Profile)
open private split from SecurityProofs.Shared.SHAKEMatrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

abbrev High (p : Profile) := Seed → Fin p.n → Fin p.n → Fin (2^(16-p.d))
abbrev Matrices (p : Profile) := Seed → Algebraic.Mat p.d p.n p.n

/-- Pack each residue together with the high bits discarded by Gen. -/
def paddedRows (p : Profile) : High p × Matrices p ≃ RawOracle p where
  toFun a s i := packEquiv p.n (fun j => (split p).symm (a.1 s i j, a.2 s i j))
  invFun t := (fun s i j => ((split p) ((packEquiv p.n).symm (t s i) j)).1,
               fun s i j => ((split p) ((packEquiv p.n).symm (t s i) j)).2)
  left_inv a := by
    apply Prod.ext <;> funext s i j <;> simp
  right_inv t := by
    funext s i
    apply (packEquiv p.n).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    simp

theorem paddedRows_uniform (p : Profile) :
    (flat (High p × Matrices p)).map (paddedRows p) = flat (RawOracle p) :=
  flat_equiv _

theorem paddedRows_gen (p : Profile) (method : p.generator = .shake)
    (a : High p × Matrices p) :
    expanded p (paddedRows p a) = a.2 := by
  funext s i j
  rw [gen_entries p method]
  let v := fun j => (split p).symm (a.1 s i j,a.2 s i j)
  change (BitVec.ofNat p.d (Ietf.read16 (SeededEncryption.bytesEquiv _ (pack v)) j.val)).toFin = _
  rw [read_pack]
  change ((split p) ((split p).symm (a.1 s i j,a.2 s i j))).2 = _
  rw [Equiv.apply_symm_apply]

end
end Frodo.Security.SHAKEMatrix
