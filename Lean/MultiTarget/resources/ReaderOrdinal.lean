import ReaderDigits
import PulseOrdinalGenArithmetic

/-! The option/product used in the branch ordinal is decoded on live
tapes. Give the machine the index and the two generated cardinalities.
It returns an actual presence flag and the two unary ranks. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Radix
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7500

variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {A : ℕ → Type} [∀ n, Fintype (A n)] (a : ∀ n, Radix (A n)) (r : ℕ → ℕ)

theorem size_eq {α : Type} [Fintype α] (b : Radix α) : b.size = Fintype.card α :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr b.read)

def pairBook (n : ℕ) := optional (product (a n) (fin (r n)))

def entry (n : ℕ) (i : ℕ) :=
  if h : i < Fintype.card (Option (A n × Fin (r n))) then
    (pairBook a r n).index ⟨i,h⟩ else none

theorem option_select {α : Type} [Fintype α] (b : Radix (Option α)) (i : ℕ) :
    (b.select i).join =
    if h : i < Fintype.card (Option α) then b.index ⟨i,h⟩ else none := by
  unfold select
  split <;> rfl

variable {i : ∀ n, X n → List ℕ → ℕ}

structure Address (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (a : ∀ n, Radix (A n)) (r : ℕ → ℕ) (i : ∀ n, X n → List ℕ → ℕ) where
  present : Read input d (fun n x ctx => (entry a r n (i n x ctx)).isSome)
  code : Digit input d a (fun n x ctx => (entry a r n (i n x ctx)).map Prod.fst)
  record : Counter input d (fun n x ctx =>
    ((entry a r n (i n x ctx)).map (fun y => y.2.val)).getD 0)

def address (index : Counter input d i)
    (count : Counter input d (fun n _ _ => Fintype.card (A n)))
    (slots : Counter input d (fun n _ _ => r n)) : Address input d a r i := by
  let total : Counter input d (fun n _ _ => Fintype.card (Option (A n × Fin (r n)))) :=
    ((count.mul slots).add (Counter.const 1)).congr (by
      intros;rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin])
  let init := Digit.start (pairBook a r) index total
  let c := Digit.join (a:=fun n => product (a n) (fin (r n))) init
  let v : Digit input d (fun n => product (a n) (fin (r n)))
      (fun n x ctx => entry a r n (i n x ctx)) :=
    ⟨c.counter.congr (by intro n x ctx _; rw [option_select];rfl)⟩
  let m : Counter input d (fun n _ _ => (a n).size) :=
    count.congr fun n _ _ _ => (size_eq (a n)).symm
  refine ⟨(Read.lt (Counter.const 0) v.counter).congr ?_, v.first m slots,
    ((v.second m slots).counter.sub (Counter.const 1)).congr ?_⟩
  · intro n x ctx _
    cases entry a r n (i n x ctx) <;> simp [number]
  · intro n x ctx _
    cases entry a r n (i n x ctx) <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Radix
