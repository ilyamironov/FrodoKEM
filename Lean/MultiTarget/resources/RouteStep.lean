import RouteMultiplex

/-! A single public local gate list for each clock slot. The only oracle
operations of this construction occur during bootstrap. -/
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
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}

open Physical.HeaderGate (Along)
variable (F : Batch p u c w q)

def onRow (v : Bits (MatrixOracle.slots p)) (r : Run p u c w q) (k : ℕ) (b : Pass) (j : ℕ)
    (ys : Pad p (rawWidth p w q k)) :=
  Along (fun x => Detect.extend (Fetch.view p _ (innerWidth p w q k)
    (v,(baseLayout p w q k r.fits).label x))) (operating r b j) (Structural.Control.chain ys)

def RunsAt (b : Pass) (j : ℕ) (gs : List (Local (Header p) (lastWire p w q k+1))) :=
  ∀ (h : Tape p) (T : Table p), Along (frame h T w q k (F h T).fits).label
    (operating (F h T) b j) (Structural.Control.chain gs)

theorem slot (b : Pass) (j : ℕ) (small : ∃ r, reach F b j r ∧ r ≤ k) :
    ∃ gs : List (Local (Header p) (lastWire p w q k+1)), RunsAt F (k:=k) b j gs := by
  obtain ⟨r,hr,le⟩ := small
  obtain ⟨gs,ok⟩ := Together.place _ hr (le.trans (raw_le p w q k)) (rows F k)
  refine ⟨gs,fun h T => ?_⟩
  let d := Fetch.saved (MatrixOracle.index p) h T
  have e : branch F d = F h T := by unfold branch d; rw [saved_eq]
  have y : onRow d (branch F d) k b j gs := ok d
  rw [e] at y
  exact y

section
variable {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}

theorem gateColumn (l : Layout wt B (Register p n)) (h : Tape p) (T : Table p)
    (inj : Function.Injective l.label) (U : Unitary I)
    (gs : List (Local (Header p) n)) (a : Along l.label U (Structural.Control.chain gs))
    (x : I) :
    Assembly.gate h T (block (gs.map Op.localGate)) (l.pack (EuclideanSpace.single x 1)) =
    l.pack (U (EuclideanSpace.single x 1)) := by
  rw [Structural.Control.block_eq,l.single,l.expand]
  exact a.column inj x
end

theorem frame_inj (h : Tape p) (T : Table p) (w q k : ℕ) (hn : n ≤ 2*q) :
    Function.Injective (frame h T w q k hn).label := by
  intro x y eq
  exact injective w q k hn (congrArg Prod.snd ((Fetch.view p _ (innerWidth p w q k)).injective
    (Detect.extend_injective p (rawWidth p w q k) eq)))

def FitsOn (k : ℕ) := ∀ b, Ready (q+q) b → ∀ j, j < 4*q → ∃ r, reach F b j r ∧ r ≤ k

abbrev LocalSteps (p : Profile) (w q k : ℕ) := Pass → ℕ → List (Local (Header p) (lastWire p w q k+1))

def asSteps (g : LocalSteps p w q k) : stepsType p w q k := fun b j => (g b j).map Op.localGate

theorem steps (room : FitsOn F k) :
    ∃ gs : LocalSteps p w q k, ∀ h T, ColumnsAt F k h T (asSteps (w:=w) (q:=q) (k:=k) gs) := by
  have chooseSlot (b : Pass) (j : ℕ) :
      ∃ gs : List (Local (Header p) (lastWire p w q k+1)),
        Ready (q+q) b → j < 4*q → RunsAt F (k:=k) b j gs := by
    by_cases e : Ready (q+q) b ∧ j < 4*q
    · obtain ⟨g,ok⟩ := slot F b j (room b e.1 j e.2)
      exact ⟨g,fun _ _ => ok⟩
    · exact ⟨[],fun a b => (e ⟨a,b⟩).elim⟩
  choose f hf using chooseSlot
  refine ⟨f,?_⟩
  intro h T
  dsimp only [ColumnsAt]
  intro b hb j hj x _
  exact gateColumn (frame h T w q k (F h T).fits) h T (frame_inj h T w q k (F h T).fits)
    (operating (F h T) b j) (f b j) (hf b j hb hj h T) x

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
