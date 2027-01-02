import StructFamily
import MatFull
import MatPhysicalSize

/-! Place the live sparse register between the fetched oracle bits and the
test workspace. The blank input and readout use only finite instructions.
The scan implementation has a separate, cardinality-dependent time bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell RewindAmplify SparseDB
variable {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
  (h : Tape p) (T : Table p) (l : Layout wt B (Register p (w+1)))

abbrev widthLast (p : Profile) (w : ℕ) := (MatrixOracle.slots p+w+1)+1+(MatrixOracle.slots p+w+1+2)

def bundle (h : Tape p) (T : Table p) (l : Layout wt B (Register p (w+1))) :
    Layout wt B (Register p (widthLast p w+1)) :=
  MatrixOracle.Circuit.layout (MatrixOracle.index p) h T l

def launch (p : Profile) (w : ℕ) : Ops p (widthLast p w) := Fetch.beginOps (MatrixOracle.index p) w

theorem launch_ok (x : I) (init : l.label x = initial p _) :
    prepared (gate h T (block (launch p w))) (initial p _) =
      (bundle h T l).pack (EuclideanSpace.single x 1) := by
  rw [Layout.single]
  change _ = Loader.vector (Detect.extend (Fetch.view p (MatrixOracle.slots p) w (Fetch.saved (MatrixOracle.index p) h T,l.label x)))
  rw [init]
  exact Fetch.begin_ok _ _ _ _

def accept (P : I → Prop) :=
  markedImage l (Finset.univ.filter P)

def check (E : Loader.Mem p → Finset (Register p (w+1))) : Ops p (widthLast p w) :=
  MatrixOracle.Circuit.inspect (w:=w) (MatrixOracle.index p) E

abbrev output (p : Profile) (w : ℕ) : Fin (widthLast p w+1) :=
  Detect.flag (MatrixOracle.slots p+w+1)

theorem read_ok (P : I → Prop) (E : Loader.Mem p → Finset (Register p (w+1)))
    (ok : E (Loader.loaded h T) = accept l P) (x : I) (hx : wt x ≤ B) (y)
    (hy : prepared (gate h T (block (check E))) ((bundle h T l).label x) y ≠ 0) :
    y ∈ probeBit p (output p w) ↔ P x := by
  have e : BasisTest l (Finset.univ.filter P) (LinearIsometryEquiv.refl ℂ _)
      (E (Loader.loaded h T)) := by rw [ok]; exact markedImage_test _ _
  have a := MatrixOracle.Circuit.inspect_ok (MatrixOracle.index p) h T l _ E e x hx y hy
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using a

theorem size_poly {w : ℕ → ℕ} (p : Profile) (hw : Poly w) :
    Poly (fun n => widthLast p (w n)) := by
  have h := ((Poly.const (MatrixOracle.slots p)).add hw).add (Poly.const 1)
  exact (h.add (Poly.const 1)).add (h.add (Poly.const 2))

theorem check_length (E : Loader.Mem p → Finset (Register p (w+1))) :
    (check E).length ≤ (4*(MatrixOracle.slots p+(w+1))+3) *
      (Place.eventSet (Fetch.view p (MatrixOracle.slots p) w) (fun d => E (Fetch.memory (MatrixOracle.index p) d))).card :=
  Detect.detector_bound _

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
