import DirectEventCompose
import DirectEventBudget

/-! Lower the whole readout to a single reversible program by retaining
each intermediate Boolean layer. Each layer is executed twice, except
for the final output copy. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open NormalForm.BitCircuit
variable {k d : ℕ}

open Hardware QuantumSparseStorage.Reversible

variable [NeZero u]

def lowerGates (w u c : ℕ) [NeZero u] : (ops : List (Opcode p)) →
    Device (detector w u c ops).eval
  | [] => single (fun _ : Unit => terminal p w u c)
  | op::xs => (single (sendBit (w:=w) (u:=u) (c:=c) (k:=xs.length) op)).prepend
      (lowerGates w u c xs)

def stageCost (p : Profile) (w u c t : ℕ) :=
  widthBound p w u c t * (2 * rowBound p w u c + 1)

def lastCost (p : Profile) (w u c : ℕ) := 2 * terminalBound p w u c + 1

def gateBudget (p : Profile) (w u c t : ℕ) :=
  t * (2 * (78 * stageCost p w u c t)) + 78 * lastCost p w u c

def extraBudget (p : Profile) (w u c t : ℕ) :=
  t * ((3 * stageCost p w u c t + 2) + widthBound p w u c t) + (3 * lastCost p w u c + 2)

theorem one_layer (op : Opcode p) (le : k ≤ d) :
    layerCost (sendBit (w:=w) (u:=u) (c:=c) (k:=k) op) ≤ stageCost p w u c d := by
  unfold layerCost
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    show (clean (sendBit (w:=w) (u:=u) (c:=c) (k:=k) op i)).gates ≤
      2 * rowBound p w u c + 1 from ?_)) ?_
  · rw [clean_cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (sendBit_size op i)) _
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((small ..).trans (width_mono _ _ _ _ le))

theorem final_layer (p : Profile) (w u c : ℕ) :
    layerCost (fun _ : Unit => terminal p w u c) ≤ lastCost p w u c := by
  rw [layerCost,Fintype.sum_unique,clean_cost]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (terminal_size p w u c)) _

theorem bound_aux (ops : List (Opcode p)) (le : ops.length ≤ d) :
    (lowerGates w u c ops).gates ≤
      ops.length * (2 * (78 * stageCost p w u c d)) + 78 * lastCost p w u c ∧
    (lowerGates w u c ops).bits ≤
      ops.length * ((3 * stageCost p w u c d + 2) + widthBound p w u c d) +
        (3 * lastCost p w u c + 2) := by
  induction ops with
  | nil =>
    have h := final_layer p w u c
    simp only [List.length_nil,zero_mul,zero_add]
    exact ⟨Nat.mul_le_mul_left 78 h, (single_bits (fun _ : Unit => terminal p w u c)).le.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 2)⟩
  | cons op xs ih =>
    have le' : xs.length ≤ d := (Nat.le_succ _).trans le
    have h := one_layer (w:=w) (u:=u) (c:=c) op le'
    have sz := (small p w u c xs.length).trans (width_mono _ _ _ _ le')
    obtain ⟨a,b⟩ := ih le'
    let F := sendBit (w:=w) (u:=u) (c:=c) (k:=xs.length) op
    have fb : (lowerGates w u c (op :: xs)).bits =
        3 * layerCost F + 2 + (Fintype.card (Cell p w u c xs.length) +
          (lowerGates w u c xs).bits) :=
      (Device.prepend_bits (single F) (lowerGates w u c xs)).trans
        (congrArg (· + (Fintype.card (Cell p w u c xs.length) +
          (lowerGates w u c xs).bits)) (single_bits F))
    rw [fb]
    simp only [lowerGates,Device.prepend_gates,single_gates,List.length_cons,
      Nat.succ_mul xs.length]
    dsimp only [F]
    omega

theorem bounds (ops : List (Opcode p)) (le : ops.length ≤ d) :
    (lowerGates w u c ops).gates ≤ gateBudget p w u c d ∧
    (lowerGates w u c ops).bits ≤ extraBudget p w u c d := by
  obtain ⟨a,b⟩ := bound_aux (w:=w) (u:=u) (c:=c) ops le
  exact ⟨a.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _),
    b.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
