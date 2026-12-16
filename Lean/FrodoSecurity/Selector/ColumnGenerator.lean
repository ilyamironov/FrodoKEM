import Selector.FigureKeysDefs

/-! Realize the uniform matrix-seed map while retaining a fixed public
matrix generator. The two SHAKE inputs have different lengths. -/
namespace Frodo.Security.Figure5Matching
open Frodo Ietf
open Frodo.KEM (Profile)
open private Figure5Expansion.extend from SecurityProofs.Figure5.ExpansionPrimitives

/-- Install a shared 16-byte prefix at every master-seed input of the
profile XOF, leaving AES and all other input lengths unchanged. -/
def matrixFamily (p : Profile) (base : Primitives) (h : SeedMap) : Primitives where
  aes128 := base.aes128
  shake alg input len :=
    if alg = p.xof then
      if hl : input.length = 16 then
        let z : Bytes 16 := ⟨input.toArray, by simpa using hl⟩
        Vector.ofFn fun i => Figure5Expansion.extend (h z) base alg input i.val
      else base.shake alg input len
    else base.shake alg input len

theorem matrixFamily_table (p : Profile) (base : Primitives) (h : SeedMap) (z : Bytes 16) :
    (AlgebraicIetf.ops p (matrixFamily p base h)).matrixSeed z = h z := by
  change (matrixFamily p base h).shake p.xof (octets z) 16 = h z
  apply Vector.ext
  intro i _
  simp [matrixFamily, octets, Figure5Expansion.extend]

private theorem matrixFamily_row (p : Profile) (base : Primitives) (h : SeedMap)
    (s : Bytes 16) (i len : ℕ) :
    (matrixFamily p base h).shake .shake128 (le16 i ++ octets s) len =
      base.shake .shake128 (le16 i ++ octets s) len := by
  simp [matrixFamily, le16, octets]

theorem matrixFamily_design (p : Profile) (base : Primitives) (h : SeedMap) (z : Bytes 16) :
    design p (matrixFamily p base h) z = (AlgebraicIetf.ops p base).gen (h z) := by
  rw [design, matrixFamily_table]
  have eq : Gen p (matrixFamily p base h) (h z) = Gen p base (h z) := by
    unfold Gen genTable
    cases p.generator with
    | aes => rfl
    | shake => simp only [matrixFamily_row]
  exact congrArg AlgebraicIetf.ofWords eq

end Frodo.Security.Figure5Matching
