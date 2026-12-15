import SecurityProofs.AppendixC.USimulation

/-! Classical access to a fixed expansion table. The program may adapt to
previous answers. An ordinary oracle operation must be common to all tables
that reach the node, while a lookup may branch on one table entry. -/
namespace Frodo.Security.GHS
open OracleComp OracleSpec USimulation

variable {I R V ι α : Type} {spec : OracleSpec.{0,0} ι}

/-- At most b tagged expansion lookups and q units of ordinary query cost. -/
inductive XBudget (cost : ι → ℕ) :
    ℕ → ℕ → ((I ⊕ R → V) → OracleComp spec α) → Prop where
  | pure {b q} (a : α) : XBudget cost b q (fun _ => pure a)
  | failure {b q} : XBudget cost b q (fun _ => failure)
  | step {b q} (i : ι) (x : spec.domain i)
      (k : spec.range i → (I ⊕ R → V) → OracleComp spec α)
      (h : cost i ≤ q) (next : ∀ y, XBudget cost b (q - cost i) (k y)) :
      XBudget cost b q (fun T => OracleComp.lift (query (spec := spec) i x) >>= fun y => k y T)
  | lookup {b q} (x : I ⊕ R) (k : V → (I ⊕ R → V) → OracleComp spec α)
      (next : ∀ v, XBudget cost b q (k v)) :
      XBudget cost (b+1) q (fun T => k (T x) T)

variable {cost : ι → ℕ} {b q : ℕ} {A : (I ⊕ R → V) → OracleComp spec α}

/-- Fixing the table leaves the ordinary per-path query bound intact. -/
theorem XBudget.within (h : XBudget cost b q A) (T : I ⊕ R → V) : Within cost (A T) q := by
  induction h with
  | pure | failure => trivial
  | step i x k h next ih => exact ⟨h, ih⟩
  | lookup x k next ih => exact ih (T x)

theorem XBudget.mono (h : XBudget cost b q A) {q' : ℕ} (le : q ≤ q') :
    XBudget cost b q' A := by
  induction h generalizing q' with
  | pure a => exact .pure a
  | failure => exact .failure
  | step i x k h next ih => exact .step i x k (h.trans le) fun y => ih y (Nat.sub_le_sub_right le _)
  | lookup x k next ih => exact .lookup x k fun v => ih v le

end Frodo.Security.GHS
