import DirectEventCompose
import StructExprTape

/-! Number and serialize the entire reversible readout as an ordinary
local gate block, with explicit token, wire and primitive bounds. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
open QuantumPuncture Structural.Control NormalForm.BitCircuit
open QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {I O J A B H : Type} {n : ℕ}
open Frodo Figure5Profile Figure5Expansion Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Simulation StructPort.Route
set_option synthInstance.maxSize 7500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Device
variable {I : Type} [Fintype I] {f : Fn I Unit} (d : Device f)

def space := Fintype.card I + (1 + d.bits)

theorem positive : 0 < d.space := by unfold space; omega

def place : Wiring I Unit d.Room d.space := by
  letI := d.finite
  simpa only [space,Fintype.card_unit,bits] using Wiring.standard I Unit d.Room

def blockOps (p : Profile) : List (Op p d.space) :=
  (d.emit d.place (Header p)).map Op.localGate

def tape (p : Profile) := streamPos (d.blockOps p) d.positive

variable {p : Profile}

theorem run (h : Tape p) (T : Table p)
    (x : Register p d.space) (clean : ∀ j, x.2 (d.place.tmp j) = false)
    (s : State (Register p d.space)) :
    gate h T (bootPos (d.tape p) d.positive) s
      (add d.place.dst x (f (x.2 ∘ d.place.src))) = s x := by
  rw [tape,parsePos,blockOps,block_eq]
  exact d.ok _ _ clean s

theorem length_bound (p : Profile) : (d.tape p).length ≤ (3*d.space+6)*(d.gates+1) := by
  refine (lenPos _ d.positive).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
  rw [blockOps,List.length_map]
  exact d.length _ _

theorem physical (p : Profile) (q : ℕ) :
    blockPhysical q (d.blockOps p) ≤ d.gates+1 := by
  rw [blockOps,physical_eq,price_eq (d.plain _ _)]
  exact Nat.add_le_add_right (d.length _ _) _

theorem scratch_free (p : Profile) (a : ℕ) :
    ∀ g ∈ d.emit d.place (Header p), g.scratch a = 0 :=
  fun g hg => (d.plain _ _ g hg a).2

end Device

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
