import ReaderGuardOrder
import ReaderGuardTerminal

/-! Reusable equality rules for tape readers of expressions with a
variable source base and a variable number of arguments. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U C : ℕ → ℕ} {d : ℕ}

abbrev Scan (p : Profile) (U C : ℕ → ℕ) (d : ℕ) :=
  Item (packetInput p U C true) d (missing p)

variable {I A : Type} [Fintype A] [Rank A] {src : I → ℕ}
    {n : ℕ} {x : Packet p (U n) (C n)} {r : List ℕ}

theorem scanBoth {b c : Scan p U C d} {B D : Expr I}
    (left : b.val n x r = plan p src B) (right : c.val n x r = plan p src D) :
    (Item.both (formulaGates p) b c).val n x r = plan p src (Source.Adaptive.Readout.both B D) := by
  change Streaming.Formula.lut (formulaGates p) _ (b.val n x r) (c.val n x r) _ = _
  rw [left,right]
  rfl

theorem scanEither {b c : Scan p U C d} {B D : Expr I}
    (left : b.val n x r = plan p src B) (right : c.val n x r = plan p src D) :
    (Item.either (formulaGates p) b c).val n x r = plan p src (either B D) := by
  change Streaming.Formula.lut (formulaGates p) _ (b.val n x r) (c.val n x r) _ = _
  rw [left,right]
  rfl

theorem scanAny {size : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    {bound : Counter (packetInput p U C true) d size} {body : Scan p U C (d+2)}
    {f : A → Expr I} (h : size n x r = Fintype.card A)
    (eq : ∀ j, body.val n x ((Fintype.card A-1-Rank.position j)::Rank.position j::r) =
      plan p src (f j)) :
    (Item.vector (formulaGates p) bound body).val n x r = plan p src (anyOf f) := by
  rw [plan_anyOf]
  exact Item.vector_rank (formulaGates p) bound body n x r (fun j => plan p src (f j)) h eq

theorem bind_val {T : Type} [Fintype T] {f : ∀ n, Packet p (U n) (C n) → List ℕ → T}
    (test : Read (packetInput p U C true) d f) (F : T → Scan p U C d) :
    (Item.bind test F).val n x r = (F (f n x r)).val n x r := rfl

theorem choose_val {f : ∀ n, Packet p (U n) (C n) → List ℕ → Bool}
    (test : Read (packetInput p U C true) d f) (b c : Scan p U C d) :
    (Item.choose test b c).val n x r = if f n x r then b.val n x r else c.val n x r := rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
