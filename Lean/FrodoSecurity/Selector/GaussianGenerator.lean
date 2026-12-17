import SecurityProofs.Classical.Figure5.FreshGenSource

/-! # Realizing an ideal matrix table with IETF byte primitives

The table is indexed by the published seed bytes. Reuse the existing row
and counter encoders after transporting the index along the byte equivalence.
This is a pointwise representation theorem. It does not assert that arbitrary
tables arise from AES permutations or that concrete generators are uniform.
-/
namespace Frodo.Security.Figure5Matching

open Frodo Ietf Algebraic
open Frodo.KEM (Profile)
open SeededEncryption (bytesEquiv)

noncomputable section

/-- Install the desired matrix table while retaining the supplied background
primitives on calls outside the generator interface. -/
def generatorPrimitives (p : Profile) (base : Primitives)
    (w : Bytes 16 → Mat p.d p.n p.n) : Primitives :=
  Figure5FreshGenSource.family p base (fun k => w (bytesEquiv 16 k))

theorem generatorPrimitives_gen (p : Profile) (base : Primitives)
    (w : Bytes 16 → Mat p.d p.n p.n) (s : Bytes 16) :
    (AlgebraicIetf.ops p (generatorPrimitives p base w)).gen s = w s := by
  obtain ⟨k, rfl⟩ := (bytesEquiv 16).surjective s
  exact Figure5FreshGenSource.gen_eq p base (fun i => w (bytesEquiv 16 i)) k

/-- A single family represents every table at every seed, for every profile. -/
theorem gaussianGenerator (p : Profile) :
    ∃ base : (Bytes 16 → Mat p.d p.n p.n) → Primitives,
      ∀ (w : Bytes 16 → Mat p.d p.n p.n) (s : Bytes 16),
        (AlgebraicIetf.ops p (base w)).gen s = w s := by
  let bg : Primitives := ⟨fun _ a => a, fun _ _ n => Vector.replicate n 0⟩
  exact ⟨generatorPrimitives p bg, generatorPrimitives_gen p bg⟩

end
end Frodo.Security.Figure5Matching
