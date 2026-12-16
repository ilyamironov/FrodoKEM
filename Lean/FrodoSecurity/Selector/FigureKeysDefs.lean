import Selector.FigureBuffers
import Selector.FigureSeeded
import SecurityProofs.Figure5.WeightDefs

/-! Raw buffers and the seeded public design for Figure 5. -/
namespace Frodo.Security.Figure5Matching
open Frodo Algebraic Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open GHS25.Selector.Shift.Frodo (Batch signedPair)
open scoped Classical
noncomputable section
local instance (d : ℕ) : CommRing (Residue d) := Fin.instCommRing (2 ^ d)

/-- A raw key buffer gives eight column tapes, each ordered as (e, −s). -/
def readKey (p : Profile) (v : Buffers p) : Batch (Residue p.d) p.n :=
  let k := AdaptiveNoise.readSlots p .key v.1
  fun j => signedPair p.d p.n ((fun i => (k (SampleBudget.keyS i j) : Residue p.d)),
    fun i => (k (SampleBudget.keyE i j) : Residue p.d))

def design (p : Profile) (base : Primitives) (z : Bytes 16) : Mat p.d p.n p.n :=
  let o := AlgebraicIetf.ops p base
  o.gen (o.matrixSeed z)

/-- Only the derived seed and the eight columns enter the public key. -/
def published (p : Profile) (base : Primitives) (z : Bytes 16)
    (y : Fin 8 → Fin p.n → Residue p.d) : Pub p :=
  ⟨(AlgebraicIetf.ops p base).matrixSeed z, fun i j => y j i⟩

/-- One encryption uses only its addressed expansion buffer. -/
def encryptBuffer (p : Profile) (base : Primitives) (pk : Pub p) (m : Field p)
    (r : Seed p) (v : Buffers p) : Body p :=
  (pke p (primitives p base (unpack p (fun _ => v)))).encrypt pk m r

end
end Frodo.Security.Figure5Matching
