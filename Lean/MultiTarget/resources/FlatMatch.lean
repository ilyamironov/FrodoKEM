import FlatMatchOrder

/-! Stream the equality fold from a width counter, a history wire
    counter and a reader for a single expected bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (plan plan_size missing formulaGates)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Match (operands combine position)

def matchesReader (p : Profile) {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {d m : ℕ} {b : ℕ → ℕ} {src : ∀ n, X n → List ℕ → Fin m ⊕ Fin (b n) → ℕ}
    {f : ∀ n, BitRecord.Format m (b n)}
    (count : Counter input d (fun n _ _ => b n))
    {u : ∀ n, X n → List ℕ → ℕ} (wire : Counter input (d+2) u)
    {e : ∀ n, X n → List ℕ → Formula.Plan (Token p)}
    (body : Formula.Scanned input (d+2) (missing p) e)
    (hw : ∀ n x r, r.length = d → ∀ i : Fin (b n),
      u n x ((b n - 1 - i.val)::i.val::r) = src n x r (.inr i))
    (he : ∀ n x r, r.length = d → ∀ i : Fin (b n),
      e n x ((b n - 1 - i.val)::i.val::r) = plan p (src n x r) (BitRecord.pick (f n i))) :
    Formula.Scanned input d (missing p) (fun n x r =>
      plan p (src n x r) (BitRecord.matchesWord (f n) (List.finRange (b n)))) where
  size := count.congr (by
    intro n x r _
    rw [plan_size,BitRecord.matches_size,List.length_finRange])
  generate {pos s k} loc cap base :=
    let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
    let a := (base.weakenBy 2).add ((Counter.const 2).mul j)
    let v := a.add (Counter.const 1)
    let ends := base.add ((Counter.const 3).mul count)
    let w := (ends.weakenBy 2).sub (j.add (Counter.const 1))
    let g := formulaGates p
    let cell := Formula.Scanned.leaf (zero:=missing p) g wire
    let left := cell.generate (Formula.widen loc) (cap.weakenBy 2) a
    let right := body.generate (Formula.widen loc) (cap.weakenBy 2) v
    let stop := Formula.Scanned.bit (input:=input) (d:=d) (zero:=missing p) g (Read.const true)
    let center := stop.generate loc cap (base.add ((Counter.const 2).mul count))
    let table := Formula.readTable (zero:=missing p) g (Formula.widen loc) a v w (cap.weakenBy 2)
      (Read.const Match.test)
    (((Indexed.loop count (left.append right)).append center).append
      (Indexed.loop count table.reverse).reverse).congr (by
        intro n x r hr
        rw [List.finRange,Match.order]
        refine congrArg₂ List.append (congrArg₂ List.append ?_ rfl) rfl
        apply congrArg List.flatten
        apply congrArg List.ofFn
        funext i
        dsimp only
        rw [hw n x r hr i,he n x r hr i]
        rfl)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
