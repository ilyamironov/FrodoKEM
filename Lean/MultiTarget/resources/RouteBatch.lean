import RouteStep
import PhysEmit

/-! Choose a single width simultaneously for every packet, pass and tick.
The maximum is finite. Its growth with the source dimensions is separate. -/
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
variable {p : Profile} {w n q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  let : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}

abbrev Phase (q : ℕ) := Option (Bool × Fin (q+q))

def which {q : ℕ} : Phase q → Pass
  | none => .boot
  | some (false,i) => .pre i.val
  | some (true,i) => .post i.val

theorem covers {b : Pass} (hb : Ready (q+q) b) : ∃ r : Phase q, which r = b := by
  rcases hb with rfl | ⟨i,rfl|rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some (false,i),rfl⟩
  · exact ⟨some (true,i),rfl⟩

variable (all : Packet p u c → Batch p u c w q)

theorem common (good : ∀ z, ExactBatch (all z)) : ∃ k, ∀ z, FitsOn (all z) k := by
  let := Physical.finite_public p u c
  let Z := Packet p u c × Phase q × Fin (4*q)
  let : Fintype Z := Fintype.ofFinite _
  have someWidth (v : Z) := reach_some (all v.1) (good v.1) (which v.2.1) v.2.2.val
  choose a ok using someWidth
  refine ⟨Finset.univ.sup a,fun z b hb j hj => ?_⟩
  obtain ⟨r,rfl⟩ := covers hb
  let v : Z := (z,r,⟨j,hj⟩)
  exact ⟨a v,ok v,Finset.le_sup (f:=a) (Finset.mem_univ v)⟩

structure Compiled where
  room : ℕ
  gates : Packet p u c → LocalSteps p w q room
  sound : ∀ z h T, ColumnsAt (all z) room h T (asSteps (w:=w) (q:=q) (k:=room) (gates z))

def build (good : ∀ z, ExactBatch (all z)) : Compiled all :=
  let h := common all good
  let width := h.choose
  let e (z : Packet p u c) := steps (all z) (h.choose_spec z)
  ⟨width,fun z => (e z).choose,fun z => (e z).choose_spec⟩

variable {all}
def Compiled.output (a : Compiled all) (z : Packet p u c) :=
  joined (all z) z.1.candidate a.room (asSteps (w:=w) (q:=q) (k:=a.room) (a.gates z))

theorem Compiled.correct (a : Compiled all) (z : Packet p u c) (h : Tape p) (T : Table p) :
    Elementary (frame h T w q a.room (all z h T).fits) h T z.1.candidate (all z h T).tree
      (Branch.put (Classical.arbitrary (Field p)) (emptyInit
        (EuclideanSpace.single (Source.blank p w false) 1)))
      (a.output z) (q+q) (4*q) (Physical.emptyEntry p w) :=
  elementary (all z) z.1.candidate _ h T _ (a.sound z h T)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
