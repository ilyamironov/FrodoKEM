import MatRowCore
import SecurityProofs.Figure5.ExpansionPrimitives

/-! A single seed-indexed public matrix oracle. Ciphertext computation for
a registered key uses only its matrix and the tagged encryption row. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500
variable {p : Profile} {u : ℕ}

def registered (A : Oracle p) (pk : Fin u → Pub p) : Fin u → Matrix p :=
  fun i => A (pk i).seedA

theorem same_seed (A : Oracle p) (pk : Fin u → Pub p) (i j : Fin u)
    (h : (pk i).seedA = (pk j).seedA) :
    registered A pk i = registered A pk j := congrArg A h

def fromRow (a : Matrix p) (pk : Pub p) (m : Field p) {len : ℕ} (raw : Ietf.Bytes len) :
    Body p :=
  let x := AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw 0 p.d 8 p.n)
  let e := AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw (8*p.n) p.d 8 p.n)
  let f := AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw (2*(8*p.n)) p.d 8 8)
  ⟨x*a + e, x*pk.B + f + AlgebraicIetf.ofWords (Ietf.Encode p m)⟩

def encrypt (a : Matrix p) (T : Table p) (pk : Pub p) (m : Field p) (s : Seed p) : Body p :=
  fromRow a pk m (T .enc s)

theorem encrypt_ofBase (T : Table p) (pk : Pub p) (base : Ietf.Primitives) :
    encrypt (ofBase p base pk.seedA) T pk = (pke p (primitives p base T)).encrypt pk := by
  funext m s
  have aligned (k : ℕ) (h : k = 2*Fintype.card (AdaptiveNoise.slots p.n .enc)) :
      encrypt (ofBase p base pk.seedA) T pk m s =
        fromRow (ofBase p base pk.seedA) pk m
          ((primitives p base T).shake p.xof (0x96 :: Ietf.octets s) k) := by
    subst k
    exact congrArg (fromRow (ofBase p base pk.seedA) pk m) (shake_row p base T .enc s).symm
  rw [aligned (2*(2*(8*p.n)+64)) (by rw [(AdaptiveNoise.slot_counts p.n).2]; ring)]
  change _ = Algebraic.encrypt (AlgebraicIetf.ops p (primitives p base T)) pk m s
  simp only [Algebraic.encrypt, AlgebraicIetf.ops, AlgebraicIetf.encNoise,
    Figure5Expansion.matrix p base T pk.seedA, fromRow, ofBase]

theorem encrypt_eq (T : Table p) (pk : Pub p) (l r : Ietf.Primitives)
    (h : ofBase p l pk.seedA = ofBase p r pk.seedA) :
    (pke p (primitives p l T)).encrypt pk = (pke p (primitives p r T)).encrypt pk := by
  rw [← encrypt_ofBase, ← encrypt_ofBase, h]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
