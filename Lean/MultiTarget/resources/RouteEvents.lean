import RouteInitialize

/-! A readout table is computed from a public packet. The memory argument
ranges over the finite oracle bank. Only the fetched branch is ever used. -/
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
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d : ℕ}

open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c : ℕ}


structure Run (p : Profile) [LinearOrder (Derive p)] (u c w q : ℕ) where
  height : ℕ
  fits : height ≤ 2*q
  tree : Control.Tree (Physical.Base p w) (GHS5.Slot u c) (Field p) (Entry p w)
    ((GHS5.Slot u c → Field p) × (GHS5.Slot u c → Seed p) × Bool) Prod.fst

abbrev Batch (p : Profile) [LinearOrder (Derive p)] (u c w q : ℕ) :=
  Tape p → Table p → Run p u c w q

variable (F : Batch p u c w q) (m : GHS5.Slot u c → Field p) (k : ℕ)
  (h : Tape p) (T : Table p)

def readTable (F : Batch p u c w q) (m : GHS5.Slot u c → Field p) (k : ℕ) (i : Option ℕ) (mem : Loader.Mem p) :=
  let env := Loader.unpack p mem
  let r := F env.1 env.2
  Joint.accept (baseLayout p w q k r.fits) (QuantumPuncture.Rewind.Control.Structural.test m r.tree r.height i)

abbrev stepsType (p : Profile) (w q k : ℕ) := Pass → ℕ → Ops p (lastWire p w q k)

def joined (F : Batch p u c w q) (m : GHS5.Slot u c → Field p) (k : ℕ) (steps : stepsType p w q k) : Pieces p (lastWire p w q k) where
  start := launch p (innerWidth p w q k)
  step := steps
  read i := check (readTable F m k i)
  out _ := output p (innerWidth p w q k)

attribute [local irreducible] launch check baseLayout
theorem read (steps : stepsType p w q k) (i : Option ℕ)
    (x : Physical.Label p w (F h T).height) (hx : Physical.cost p w (F h T).height x ≤ 2*(q+q))
    (y) (hy : prepared (Assembly.gate h T (block ((joined F m k steps).read i)))
      ((frame h T w q k (F h T).fits).label x) y ≠ 0) :
    y ∈ probeBit p ((joined F m k steps).out i) ↔ QuantumPuncture.Rewind.Control.Structural.test m (F h T).tree (F h T).height i x := by
  exact read_ok h T (baseLayout p w q k (F h T).fits) (QuantumPuncture.Rewind.Control.Structural.test m (F h T).tree (F h T).height i) (readTable F m k i)
    (by unfold readTable; rw [Loader.unpack_loaded]) x hx y hy

def ColumnsAt (steps : stepsType p w q k) : Prop :=
  let r := F h T
  let a := frame h T w q k r.fits
  ∀ b, Ready (q+q) b → ∀ j, j < 4*q → ∀ x,
    live (right weight) r.tree r.height (2*(q+q)) b j x →
    Assembly.gate h T (block (steps b j)) (a.pack (EuclideanSpace.single x 1)) =
      a.pack ((tick r.tree r.height b j).eval (Physical.emptyEntry p w)
        (EuclideanSpace.single x 1))

theorem elementary (steps : stepsType p w q k) (ok : ColumnsAt F k h T steps) :
    Elementary (frame h T w q k (F h T).fits) h T m (F h T).tree
      (Branch.put (Classical.arbitrary (Field p)) (emptyInit
        (EuclideanSpace.single (Source.blank p w false) 1)))
      (joined F m k steps) (q+q) (4*q) (Physical.emptyEntry p w) :=
  by
    constructor
    · exact initialized h T w q k (F h T).fits
    · exact ok
    · exact fun i => read F m k h T steps (i.map Fin.val)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
