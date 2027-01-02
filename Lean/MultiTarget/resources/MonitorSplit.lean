import AddressExecution

/-! Separate private evaluation from the local and shared-switching costs.
The linear rate covers a shared invocation, including both permutations.
The nonlinear tariff is used only at actual private invocations. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation PrivateCoins Assembly Figure5LimitedEncoding
open Binary (Listing Probe instructions probeInstructions)
open scoped Classical
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 8500
variable {p : Profile} {w : ℕ}

local notation "loc" => localRate (portWidth p)

private theorem one (g : Instr p w) (t : ℕ) :
    g.price t ≤ loc + g.lower.calls * queryWork t (bits p) := by
  have pos : 1 ≤ loc := by unfold localRate; omega
  have lo {x y : ℕ} (h : x ≤ loc) : x ≤ loc+y := h.trans (Nat.le_add_right _ _)
  cases g with
  | legacy g =>
    rw [Instr.price]
    cases g with
    | localGate g => exact lo (g.price _).1
    | shared | tap | drive => exact lo pos
    | privateHash =>
      change _ ≤ loc + 1 * queryWork t (bits p)
      rw [one_mul]
      exact (hash_cost p t).trans (Nat.le_add_left _ _)
  | queryH =>
    change _ ≤ loc + 1 * queryWork t (bits p)
    rw [one_mul]
    exact (hash_cost p t).trans (Nat.le_add_left _ _)
  | queryT =>
    apply lo
    change 6*(8*p.seedSEBytes)+1 ≤ loc
    unfold localRate portWidth keyBits
    omega
  | _ => exact lo pos

theorem split_bill (xs : List (Instr p w)) (t : ℕ) :
    bill t xs ≤ xs.length*loc + (run xs).calls * queryWork t (bits p) + 1 := by
  apply Nat.succ_le_succ
  induction xs with
  | nil => simp [run,Program.calls,charge]
  | cons g gs ih =>
    change g.price t + charge t gs ≤ _
    rw [List.length_cons,Nat.succ_mul,run,Program.calls,Nat.add_mul]
    have := one g t
    omega

theorem count_le (xs : List (Instr p w)) : (run xs).calls ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons g gs ih =>
    have h : g.lower.calls ≤ 1 := by
      cases g with
      | legacy a => cases a <;> first | exact le_rfl | exact Nat.zero_le _
      | _ => first | exact le_rfl | exact Nat.zero_le _
    rw [run,Program.calls,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add ih h

private theorem traces (j : Fin (w+1)) (ps : List (Probe p w)) (t : ℕ) :
    (ps.map (probeFee t)).sum ≤
      2*(ps.map probeInstructions).sum*loc +
      ((ps.map (cell j)).map (Cell.cost 1 0 0)).sum * queryWork t (bits p) + 4*ps.length := by
  induction ps with
  | nil => simp
  | cons x ps ih =>
    have b := split_bill x.before t
    have a := split_bill x.oracle t
    have d := split_bill x.test t
    simp only [Program.weighted_calls] at b a d
    simp only [List.map_cons,List.sum_cons,List.length_cons,probeFee,probeInstructions,cell,Cell.cost,
      Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at ih ⊢
    omega

theorem split_pass (l : Listing p w) (t n : ℕ) :
    passFee t l ≤ 4*instructions l*loc +
      ((interpret run l).compile n).program.calls * queryWork t (bits p) + 14*l.probes.length+12 := by
  have cs := traces l.signal l.probes t
  have b := split_bill l.boot t
  have d := split_bill l.tail t
  rw [Program.weighted_calls] at b d ⊢
  rw [Script.compile_cost]
  have h : (phaseSequence true).length = 4 := rfl
  change passFee t l ≤ 4*instructions l*loc +
    ((run l.boot).weighted 1 0 0 + 2*(((l.probes.map (cell l.signal)).map
      (Cell.cost 1 0 0)).sum + (run l.tail).weighted 1 0 0) +
      (2*(l.probes.map (cell l.signal)).length+4)*0) * queryWork t (bits p) + 14*l.probes.length + 12
  simp only [passFee,write_count,h,instructions,mul_zero,add_zero,Nat.add_mul,Nat.mul_add,
    Nat.mul_assoc] at cs ⊢
  omega

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
