import CoherentReplayNet
import CoherentPayloadBudget

/-! Bounds include all routing tests, forward and inverse traversals,
and the terminal copy. They do not contain a cardinality of the frame,
ciphertext, address, previous reply or full history. -/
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

theorem cells (p : Profile) (w u c b : ℕ) (le : k ≤ n) :
    Fintype.card (Cell p w u c b k) ≤ cellWidth p w u c b n := by
  unfold Cell
  rw [Fintype.card_sum,cardChannel]
  exact Nat.add_le_add_right (register_le _ _ _ _ le) _

variable [NeZero u] (d : Public p u c)

theorem layer_bill (op : Opcode p) (le : k ≤ n) :
    layerCost (layer d (b:=b) (w:=w) (k:=k) op) ≤ bill p w u c b n := by
  apply cost_of_size _ (cells _ _ _ _ _ le)
  rintro (a|j)
  · rw [layer,Pulse.extend_size]
    exact (row_size d op a).trans (Nat.le_add_right _ _)
  · have each (t : Time b) : (chooseTime (k:=k) d op j t).size ≤ routeSize p w u c + 1 := by
      simp only [chooseTime,both,Expr.size,Pulse.extend_size,zero_add,add_zero]
      exact Nat.add_le_add_right (route_size _ _ _ _ _ _) _
    have all := any_size _ each
    rw [cardTime,Nat.add_assoc,show 1+1 = (2:ℕ) from rfl] at all
    have h : (keep (c:=c) (k:=k) j).size = 0 := by cases j <;> rfl
    simp only [layer,either,both,Expr.size,h,unitSize]
    omega

theorem extract_bill (p : Profile) (w u c b : ℕ) :
    layerCost (extract (p:=p) (w:=w) (u:=u) (c:=c) (b:=b)) ≤ payloadWidth p w u b * 3 :=
  cost_of_size (b:=1) _ (cardPayload p w u b).le (fun _ => le_rfl)

variable (e : Physical.Entry p w) (n b : ℕ) (A : Pass) (i : ℕ)

theorem seed_bill (le : k ≤ t) :
    layerCost (seed d e n b A i k) ≤ bill p w u c b t := by
  apply cost_of_size _ (cells _ _ _ _ _ le)
  rintro (a|j)
  · exact (prime_size d e none a).trans (by unfold unitSize gateSize; omega)
  · exact Nat.zero_le _

variable {t : ℕ}
theorem stages_cost (ops : List (Opcode p)) (le : ops.length ≤ t) :
    (stages d (w:=w) b ops).gates ≤
      ops.length * (2 * (78 * bill p w u c b t)) + 78 * (payloadWidth p w u b * 3) ∧
    (stages d (w:=w) b ops).bits ≤
      ops.length * ((3 * bill p w u c b t + 2) + cellWidth p w u c b t) +
        (3 * (payloadWidth p w u b * 3) + 2) := by
  induction ops with
  | nil =>
    have h := extract_bill p w u c b
    simp only [List.length_nil,zero_mul,zero_add]
    exact ⟨Nat.mul_le_mul_left 78 h, (single_bits extract).le.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 2)⟩
  | cons op xs ih =>
    have le' : xs.length ≤ t := (Nat.le_succ _).trans le
    have h := layer_bill d (w:=w) (b:=b) op le'
    have sz := cells p w u c b le'
    obtain ⟨a,g⟩ := ih le'
    let F := layer d op (w:=w) (b:=b) (k:=xs.length)
    have fb : (stages d (w:=w) b (op :: xs)).bits =
        3 * layerCost F + 2 + (Fintype.card (Cell p w u c b xs.length) +
          (stages d (w:=w) b xs).bits) :=
      (Device.prepend_bits (single F) (stages d (w:=w) b xs)).trans
        (congrArg (· + (Fintype.card (Cell p w u c b xs.length) +
          (stages d (w:=w) b xs).bits)) (single_bits F))
    rw [fb]
    simp only [stages,Device.prepend_gates,single_gates,List.length_cons,Nat.succ_mul xs.length]
    dsimp only [F]
    omega

theorem controller_cost (ops : List (Opcode p)) (le : ops.length ≤ t) :
    (controller d e n b A i ops).gates ≤ time p w u c b t ∧
    (controller d e n b A i ops).bits ≤ space p w u c b t := by
  have z := cells p w u c b le
  have h := seed_bill d e n b A i le
  obtain ⟨g,a⟩ := stages_cost d (w:=w) b ops le
  have vg := Nat.mul_le_mul_right (2*(78*bill p w u c b t)) le
  have va := Nat.mul_le_mul_right ((3*bill p w u c b t+2)+cellWidth p w u c b t) le
  erw [controller,Device.prepend_gates,single_gates,Device.prepend_bits,single_bits,time,space]
  simp only [Nat.succ_mul t]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
