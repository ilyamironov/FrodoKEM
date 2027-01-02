import CoherentReplayCell

/-! Compose the bounded clock with the record bank. The output is
the complete payload in one sweep, independent of all oracle tables. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}

open Pulse.Payload (Pin)
variable [NeZero u] (d : Public p u c)
def extract (j : Pin p w u b) : Expr (Cell p w u c b 0) :=
  .lut (fun x _ _ => x ^^ Pulse.Payload.encode b none j)
    (.var (.inr (.inr j))) (.bit false) (.bit false)

def chain (b : ℕ) : (ops : List (Opcode p)) →
    Net (Cell p w u c b ops.length) (Pin p w u b)
  | [] => .layer extract
  | op::xs => .seq (.layer (layer d op)) (chain b xs)

theorem finish_ok (x : State p w u c) (v : Output p w u) :
    (Net.layer (extract (c:=c) (b:=b))).eval (bus d x (coded v b)) =
      Pulse.Payload.encode b v := by
  funext j
  simp [Net.eval,extract,Expr.eval,bus,coded]

theorem frozen_ok (ops : List (Opcode p)) (x : State p w u c)
    (hx : valid d x) (v : Output p w u) :
    (chain d b ops).eval (bus d x (coded v b)) = Pulse.Payload.encode b v := by
  induction ops generalizing x with
  | nil => exact finish_ok d x v
  | cons op ops ih =>
    rw [chain,Net.eval,latch d op x hx]
    exact ih _ (valid_step d op x hx)

theorem chain_ok (ops : List (Opcode p)) (x : State p w u c) (hx : valid d x)
    (A : Pass) (i l : ℕ) (ha : Pulse.index A ≤ b) (hi : l+i ≤ b) :
    (chain d b ops).eval (bus d x (running (clock b A i l))) =
      Pulse.Payload.encode b (scan d ops x A i l) := by
  induction ops generalizing x A i l with
  | nil =>
    funext j
    simp [chain,Net.eval,extract,Expr.eval,bus,running,scan]
  | cons op ops ih =>
    rw [chain,Net.eval,clocked d op x hx]
    have hx' := valid_step d op x hx
    rcases x with ⟨r,s⟩|v
    · rw [scan]
      simp only [update,clock,Pulse.phase_ok ha,Pulse.stopAt,
        min_eq_left (show i ≤ b by omega),min_eq_left (show l ≤ b by omega)]
      have bound : Pulse.fits A i (effect op r s A i) := Pulse.fits_route _ _ _ _ _
      cases e : effect op r s A i with
      | inl v => exact frozen_ok d _ _ hx' _
      | inr z =>
        obtain ⟨B,j,m⟩ := z
        rw [e] at bound
        change j+m ≤ i ∧ Pulse.index B ≤ Pulse.index A at bound
        exact ih _ hx' B j (l+m) (bound.2.trans ha) (by omega)
    · exact frozen_ok d _ _ hx' _

variable (e : Physical.Entry p w) (n b : ℕ) (A : Pass) (i : ℕ)

def seed (k : ℕ) : Cell p w u c b k → Expr (HistoryPin p w n)
  | .inl j => prime d e none n k j
  | .inr j => .bit (running (clock b A i 0) j)

def network (ops : List (Opcode p)) : Net (HistoryPin p w n) (Pin p w u b) :=
  .seq (.layer (seed d e n b A i ops.length)) (chain d b ops)

theorem result (ops : List (Opcode p)) (x : Physical.Label p w n)
    (ha : Pulse.index A ≤ b) (hi : i ≤ b) :
    (network d e n b A i ops).eval (Physical.records e n x) =
      Pulse.Payload.encode b (select d ops A i (tags n x)) := by
  let y := beginAt w u c none (tags n x)
  have valid_y : valid d y := by
    intro x h
    exact (List.not_mem_nil h).elim
  have start : (Net.layer (seed d e n b A i ops.length)).eval (Physical.records e n x) =
      bus d y (running (clock b A i 0)) := by
    funext z
    cases z with
    | inl j => exact prime_ok d e none x j
    | inr j => rfl
  rw [network,Net.eval,start]
  exact chain_ok d ops _ valid_y A i 0 ha (by omega)

theorem network_ok (V : View p u c) (ops : List (Opcode p)) (x : Physical.Label p w n)
    (ha : Pulse.index A ≤ b) (hi : i ≤ b) :
    (network (packet V) e n b A i ops).eval (Physical.records e n x) =
      Pulse.Payload.encode b (Pulse.run V w ops A i (tags n x)) := by
  rw [result _ _ _ _ _ _ _ _ ha hi,agrees]

def stages : (ops : List (Opcode p)) → Device (chain d (w:=w) b ops).eval
  | [] => single extract
  | op::xs => (single (layer (b:=b) (k:=xs.length) d op)).prepend (stages xs)

def controller (ops : List (Opcode p)) : Device (network d e n b A i ops).eval :=
  (single (seed d e n b A i ops.length)).prepend (stages d b ops)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
