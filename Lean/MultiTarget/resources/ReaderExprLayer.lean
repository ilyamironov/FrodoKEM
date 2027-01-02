import ReaderExprBridge
import ReaderLayersHardware

/-! A concrete reversible device and the numerical layer traversed by
the tape reader share their row order, temporary addresses, exact gate
budget and memory allocation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Hardware
open QuantumSparseStorage.Reversible (layerCost clean_cost)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {I O : Type} [Fintype O] [Rank O]

def singleBatch (p : Profile) (F : O → Expr I) (src : ℕ → I → ℕ) (dst : ℕ → O → ℕ) :
    Formula.Batch (Token p) where
  count := Fintype.card O
  expr s j := plan p (src s) (F (Rank.enum O j))
  dest t j := dst t (Rank.enum O j)

theorem single_cost (p : Profile) (F : O → Expr I) (src : ℕ → I → ℕ) (dst : ℕ → O → ℕ) :
    (singleBatch p F src dst).cost = layerCost F := by
  simp only [Formula.Batch.cost,singleBatch,List.sum_ofFn,plan_size,layerCost,clean_cost]
  exact Equiv.sum_comp (Rank.enum O) (fun i => 2*(F i).size+1)

theorem single_realizes (p : Profile) (w : ℕ) (F : O → Expr I)
    (src : ℕ → I → ℕ) (dst : ℕ → O → ℕ) (s t base : ℕ) :
    Device.Realizes (single F) (fields (p:=p) (w:=w)) reverseTag
      (src s) (dst t) s t base []
      (Formula.Batch.layer (formulaGates p) (singleBatch p F src dst) reverseTag) := by
  apply Device.Realizes.terminal
  · rw [single_bits,Formula.Batch.layer,single_cost]
  · rw [single_gates,Formula.Batch.layer,single_cost]
  intro wiring h
  have each (j : O) :
      (((route F wiring).issue (Header p) j).map fields) =
        Formula.finish (formulaGates p) reverseTag (plan p (src s) (F j))
          (Formula.bank base (dst t j) (plan p (src s) (F j)).size) (dst t j) := by
    have he : ∀ i, ((wiring.tmp ∘ (route F wiring).mem j) i).val = base + i.val :=
      fun i => h.temp ((route F wiring).mem j i)
    have e := fields_emit (p:=p) (F j) wiring.src (wiring.dst j)
      (wiring.tmp ∘ (route F wiring).mem j) base he
    rw [show (fun i => (wiring.src i).val) = src s from funext h.input,h.output] at e
    rw [plan_size]
    exact e
  change (((Rank.ordered O).flatMap ((route F wiring).issue (Header p))).map fields) = _
  simp only [List.flatMap_def,List.map_flatten,Function.comp_def,each,
    Rank.ordered,List.map_ofFn,Formula.Batch.layer,singleBatch]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
