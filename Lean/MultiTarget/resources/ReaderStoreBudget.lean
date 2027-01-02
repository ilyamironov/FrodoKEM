import PulseSave
import ReaderCompare
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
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

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
variable {u c : ℕ} [NeZero u]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical QuantumSparseStorage.SlotGates
variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
  {W Q : ℕ → ℕ} (work : Counter input d (fun n _ _ => W n))
  (clock : Counter input d (fun n _ _ => Q n))

namespace Saved
def columns (p : Profile) := 1+(addressWidth p+(1+8*p.seedSEBytes))

def tableCount (p : Profile) : Counter input d (fun n _ _ => Stage.db p (Q n)) :=
  let rows := (((Counter.const 2).mul (clock.add clock)).add
    (Counter.const (Fintype.card (Derive p)))).add (Counter.const 2)
  rows.mul (Counter.const (columns p))

def pointCount (p : Profile) :
    Counter input d (fun n _ _ => Fintype.card (Store.Point p (Q n))) :=
  ((Counter.const (MatrixOracle.slots p)).add
    ((Counter.const (8*p.secBytes)).add (tableCount clock p))).congr (by
      intros
      simp only [Store.Point,Fintype.card_sum,Fintype.card_fin])

def entryCount (p : Profile) :
    Counter input d (fun n _ _ => Physical.entryWidth p (W n)) :=
  ((Counter.const (Physical.entryWidth p 0)).add work).congr (by
    intros
    unfold Physical.entryWidth
    omega)

end Saved

def storeMinimum (p : Profile) :
    Counter input d (fun n _ _ => Store.minimum p (W n) (Q n)) :=
  let price := ((Counter.const 2).mul (((Saved.pointCount clock p).mul
    (Counter.const 2)).add (Counter.const 1))).add (Counter.const 1)
  let extra := ((Counter.const 3).mul price).add (Counter.const 2)
  ((Saved.entryCount work p).add (Counter.const 3)).add extra

def storeWidth (p : Profile) : Counter input d (fun n _ _ =>
    rawWidth p (W n) (Q n) (Store.minimum p (W n) (Q n))) :=
  let log := (((Counter.const 2).mul clock).mul (Saved.entryCount work p)).add
    (storeMinimum work clock p)
  let extra := (Counter.const 1).add ((Counter.const (8*p.secBytes)).add
    ((Saved.tableCount clock p).add log))
  let width := (Counter.const (Source.Translate.spill p)).add (work.add (Counter.const 1))
  (Counter.const (MatrixOracle.slots p)).add ((width.add extra).add (Counter.const 1))

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
