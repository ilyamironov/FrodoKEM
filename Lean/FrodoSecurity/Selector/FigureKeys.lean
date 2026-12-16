import Selector.FigureKeysDefs

/-! The real byte-level expansion produces the seeded public columns,
and each encryption accesses just one entry of its tagged table. -/
namespace Frodo.Security.Figure5Matching
open Frodo Algebraic Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open GHS25.Selector.Shift.Frodo (response signed_response)
open scoped Classical
noncomputable section
local instance (d : ℕ) : CommRing (Residue d) := Fin.instCommRing (2 ^ d)

private theorem gen_eq (p : Profile) (base : Primitives) (T : Table p) :
    (AlgebraicIetf.ops p (primitives p base T)).gen = (AlgebraicIetf.ops p base).gen := by
  funext z
  exact congrArg AlgebraicIetf.ofWords (matrix p base T z)

theorem raw_key (p : Profile) (base : Primitives) (T : RawTable p) (z : Bytes 16) (sk : Seed p) :
    let o := AlgebraicIetf.ops p (primitives p base (unpack p T))
    (Algebraic.pkeKeygen o (o.matrixSeed z) sk).1 =
      published p base z (fun j => response (design p base z) (readKey p (T (.inl sk)) j)) := by
  have hz : (AlgebraicIetf.ops p (primitives p base (unpack p T))).matrixSeed z =
      (AlgebraicIetf.ops p base).matrixSeed z := master_seed p base _ z
  simp only [pkeKeygen, hz, gen_eq, keyNoise_rows, sampled_table, unpack, published,
    readKey]
  congr 1
  funext i j
  let k := AdaptiveNoise.readSlots p .key (T (.inl sk)).1
  exact (congrFun (signed_response (D := p.d) (n := p.n) (design p base z)
    (fun a => (k (SampleBudget.keyS a j) : Residue p.d))
    (fun a => (k (SampleBudget.keyE a j) : Residue p.d))) i).symm

theorem raw_enc (p : Profile) (base : Primitives) (T : RawTable p) (pk : Pub p)
    (m : Field p) (r : Seed p) :
    (pke p (primitives p base (unpack p T))).encrypt pk m r =
      encryptBuffer p base pk m r (T (.inr r)) := by
  let U : RawTable p := fun _ => T (.inr r)
  change Algebraic.encrypt (AlgebraicIetf.ops p (primitives p base (unpack p T))) pk m r =
    Algebraic.encrypt (AlgebraicIetf.ops p (primitives p base (unpack p U))) pk m r
  simp only [Algebraic.encrypt, gen_eq, encNoise_rows, sampled_table, unpack, U]
  rfl

end
end Frodo.Security.Figure5Matching
