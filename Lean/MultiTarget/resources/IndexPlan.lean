import IndexState

/-! A charged program. A bill records controller work, growth of the
auxiliary indices, and calls to public encryption. Sampling, cache access
and external requests are counted independently on the erased tree. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Game
open Figure5Public (addr)
open USimulation (Within)
open Figure5CrossReject (publicG₂)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {u cap : ℕ} {PK SK C M S D R K SS X : Type}

inductive Plan (O : Type) (u : ℕ) (M C : Type) : Type 1
  | done (v : Bool)
  | draw (X : Type) [Fintype X] [Nonempty X] (next : X → Plan O u M C)
  | challenge (i : Fin u) (m₀ m₁ : M) (next : C → Plan O u M C)
  | read (x : Bits) (next : O → Plan O u M C)
  | bill (work growth calls : ℕ) (next : Plan O u M C)

variable {O : Type}

def Plan.tree : Plan O u M C → Lazy.Tree O u M C
  | .done b => .done b
  | @Plan.draw _ _ _ _ Y _ _ f => .draw Y fun y => (f y).tree
  | .challenge i m n f => .challenge i m n fun c => (f c).tree
  | .read x f => .read x fun y => (f y).tree
  | .bill _ _ _ p => p.tree

/-- Budgets hold on every answer path, including unreachable answers. -/
def Plan.Fits : Plan O u M C → ℕ → ℕ → ℕ → ℕ → Prop
  | .done _, _, _, _, _ => True
  | @Plan.draw _ _ _ _ _ _ _ f, n, t, v, e => 0 < n ∧ ∀ y, (f y).Fits (n-1) t v e
  | .challenge _ _ _ f, n, t, v, e => 0 < n ∧ ∀ y, (f y).Fits (n-1) t v e
  | .read _ f, n, t, v, e => 0 < n ∧ ∀ y, (f y).Fits (n-1) t v e
  | .bill r s b p, n, t, v, e =>
      r ≤ t ∧ s ≤ v ∧ b ≤ e ∧ p.Fits n (t-r) (v-s) (e-b)

theorem Plan.Fits.bound {p : Plan O u M C} {n t v e : ℕ}
    (h : p.Fits n t v e) : Lazy.Bound p.tree n := by
  induction p generalizing n t v e with
  | done => exact True.intro
  | bill _ _ _ _ ih => exact ih h.2.2.2
  | draw _ _ ih | challenge _ _ _ _ ih | read _ _ ih =>
    exact ⟨h.1,fun y => ih y (h.2 y)⟩

variable (k : Keys u D M S C)

def rate := 64 + 10*k.userWidth + 12*k.cipherWidth + 20*k.splitWidth + 3*k.digestWidth
def growth := k.userWidth + k.cipherWidth + k.splitWidth + 3
def visit := 5*k.cipherWidth + k.splitWidth + 8
def warmRate := 5*k.digestWidth + 16

/-- Prices include dispatch and packing. Cache-key packing, draws and
challenge communication are accounted for separately. -/
def request : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit) → ℕ
  | .inl (.inr .G₂) =>
    16 + 2*(k.splitWidth+1) + (k.splitWidth+2) + (2*(k.splitWidth+1)+1) +
    (4*k.splitWidth+4) + (3*k.digestWidth+1)
  | .inr (.inl ()) =>
    24 + (2*k.userWidth + 2*(k.userWidth+1) + (2*k.userWidth+1)) +
    (4*k.cipherWidth+1) + (2*(k.splitWidth+1) + (k.splitWidth+2) + (2*k.splitWidth+1))
  | .inr (.inr ()) => 16 + 2*k.cipherWidth + 2*(k.cipherWidth+1)
  | _ => 4

theorem request_le (i) : request k i ≤ rate k := by
  unfold rate
  rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩) <;> simp only [request] <;> omega

def batchWork (b : Batch) := b.ticks + b.calls*(2*k.cipherWidth+4)

theorem batch_le (b : Batch) (h : b.ticks ≤ b.calls*perMatch k) :
    batchWork k b ≤ b.calls*visit k := by
  have eq : visit k = perMatch k + (2*k.cipherWidth+4) := by unfold visit perMatch; omega
  rw [eq,Nat.mul_add]
  exact Nat.add_le_add_right h _

end
end Frodo.Security.Figure5Matching.Resources.Indexed
