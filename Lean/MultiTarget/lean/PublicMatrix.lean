import PublicRows
import Selector.ColumnGenerator

/-! Realize the public-matrix hypothesis with the actual Gen input format.
The seed map need not be injective. The independent discarded bits are
part of the public oracle setup, and are available to the reduction. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Ietf Figure5Matching
open Frodo.KEM (Profile)
open SeededEncryption (bytesEquiv)
noncomputable section

def shakeAddress (p : Profile) (h : SeedMap) (_ : SHAKEMatrix.High p) (z : Bytes 16) :=
  (bytesEquiv 16).symm (h z)

def shakeBase (p : Profile) (h : SeedMap)
    (w : SHAKEMatrix.High p × SHAKEMatrix.Matrices p) : Primitives :=
  matrixFamily p (SHAKEMatrix.oracle p (SHAKEMatrix.paddedRows p w)) h

theorem shakeBase_design (p : Profile) (method : p.generator = .shake) (h : SeedMap)
    (w : SHAKEMatrix.High p × SHAKEMatrix.Matrices p) (z : Bytes 16) :
    design p (shakeBase p h w) z = w.2 (shakeAddress p h w.1 z) := by
  unfold shakeBase
  rw [matrixFamily_design]
  have he := congrFun (SHAKEMatrix.paddedRows_gen p method w) (shakeAddress p h w.1 z)
  unfold SHAKEMatrix.expanded shakeAddress at he
  rw [Equiv.apply_symm_apply] at he
  exact he

end
end Frodo.Security.SeedOnly.Wire
