import Selector.Budget
import Selector.ForkMux
import SecurityProofs.GHSFrodo.SeedMonitor

/-!
# From public instructions to the monitor budget in GHSFrodo

A naked function from tables to adversaries can encode an entire table
in a supposedly free gate. The hypothesis below supplies a uniform
instruction sequence. It contains no bound on the number of *compiled*
expansion queries. Both source counts cover the entire unamplified
monitor, including its return traversal. Screened-out
branches can use constant gates, and a transcript split uses the maximum
over its children.
-/
namespace Frodo.Security.GHSFrodo
open QuantumPuncture.Rewind GHS5
open GHS25.Selector
open scoped Classical
noncomputable section

variable {I R V J M H : Type} [Fintype H]
set_option warn.classDefReducibility false in
attribute [local instance 2000] Classical.typeDecidableEq

/-- Logical input and output are fixed before the table is chosen. -/
def CountedPlan (P : Budget.Table I R V → Public.Plan H J M) (m : J → M)
    (qXOF g : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (U : Budget.Table I R V → Multiplex.Unitary W)
    (init : W) (accept : Finset W) (x y : ℕ),
    x ≤ qXOF ∧ y ≤ g ∧ Budget.Monitor I R V U x y ∧
    ∀ T, Reprogram.iteration (P T) m 0 = QROM.acceptMass accept (RewindAmplify.prepared (U T) init)

theorem CountedPlan.witness [Nonempty I] {P : Budget.Table I R V → Public.Plan H J M}
    {m : J → M} {qXOF g : ℕ} (h : CountedPlan P m qXOF g) :
    Reprogram.Witness P m (Budget.monitor qXOF g) := by
  obtain ⟨W,inst,U,i,B,_,_,hx,hy,src,eq⟩ := h
  exact Multiplex.witness P m U i B (src.capped hx hy) eq

variable {Z PK S C K : Type} [Fintype Z] [Fintype J] [Fintype PK]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]
  [Fintype C] [Fintype K] [Nonempty K] [LinearOrder (PK × M × S)]

/-- The challenge tape is already fixed in the witness required by onePass. -/
def CountedMonitor
    (enc : Budget.Table I R V → Public.Encrypt PK M R C)
    (E : ∀ T, Online.Adversary Z J S K (enc T)) (qXOF g : ℕ) : Prop :=
  ∀ pk m ct s w, CountedPlan (fun T => (E T).serial.simulation pk s w ct) m qXOF g

theorem onePass_of_counted [Nonempty I]
    {enc : Budget.Table I R V → Public.Encrypt PK M R C}
    {E : ∀ T, Online.Adversary Z J S K (enc T)} {qXOF g : ℕ}
    (h : CountedMonitor enc E qXOF g) :
    onePass enc E (qXOF + 2*g) :=
  fun pk m ct s w => (h pk m ct s w).witness

/-- One traversal uses at most qXOF direct calls and g compressed G reads.
The monitor goes forward, applies a table-independent phase and returns.
The counted circuit must reproduce the complete unamplified readout.
Each compressed read costs two table calls for the reversible cache. -/
theorem onePass_of_two_traversals [Nonempty I]
    {enc : Budget.Table I R V → Public.Encrypt PK M R C}
    {E : ∀ T, Online.Adversary Z J S K (enc T)} {qXOF g : ℕ}
    (h : CountedMonitor enc E (2*qXOF) (2*g)) :
    onePass enc E (2*(qXOF + 2*g)) := by
  rw [Nat.mul_add]
  exact onePass_of_counted h

end
end Frodo.Security.GHSFrodo
