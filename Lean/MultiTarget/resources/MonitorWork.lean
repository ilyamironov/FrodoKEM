import MonitorSteps
import OracleCost

/-! Count the leaves of the program emitted by the monitor compiler.
The three coefficients distinguish private reads, shared reads and fixed
gates, so the inserted flag operations never consume private randomness. -/
namespace Frodo.Security.SeedOnly
open Frodo.KEM (Profile)
open QuantumPuncture.Rewind Simulation
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
variable {p : Profile} {K : Type} [Fintype K]

namespace PrivateCoins.Program

/-- Charge a private read at rate v, a shared read at x and a fixed gate
at y. Inverse gates incur the same charges in the opposite order. -/
def weighted (v x y : ℕ) : Program p K → ℕ
  | .block a => a.charge x y
  | @Program.lookup _ _ _ _ _ _ _ _ => v
  | .seq a b => a.weighted v x y + b.weighted v x y
  | .inverse a => a.weighted v x y

def leaves (a : Program p K) := a.weighted 1 1 1

theorem weighted_calls (a : Program p K) : a.calls = a.weighted 1 0 0 := by
  induction a with
  | block a =>
    rw [calls,weighted,Shared.Circuit.price]
    simp [Shared.classicalWork]
  | lookup => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse _ ih => exact ih

/-- Private reads become fixed gates after a tape is chosen. -/
theorem weighted_lower (a : Program p K) (h : Tape p) (x y : ℕ) :
    (a.lower h).charge x y = a.weighted y x y := by
  induction a with
  | block | lookup => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse _ ih => exact ih

theorem leaves_eq (a : Program p K) (h : Tape p) :
    a.leaves = (a.lower h).queries + (a.lower h).locals := by
  rw [leaves, ←weighted_lower a h, Shared.Circuit.price]
  simp [Shared.classicalWork]

theorem weighted_reserve (a : Program p K) (Y : Type) [Fintype Y] (v x y : ℕ) :
    (a.reserve Y).weighted v x y = a.weighted v x y := by
  induction a with
  | block a => exact Shared.Circuit.reserve_charge Y a x y
  | lookup => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse _ ih => exact ih

theorem weighted_le (a : Program p K) {v x y : ℕ} (hv : v ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) :
    a.weighted v x y ≤ a.leaves := by
  unfold leaves
  induction a with
  | block a =>
    rw [weighted,weighted,Shared.Circuit.price,Shared.Circuit.price]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
  | lookup => exact hv
  | seq a b ha hb => exact Nat.add_le_add ha hb
  | inverse _ ih => exact ih

end PrivateCoins.Program

namespace Assembly
open PrivateCoins

def Instruction.cost (v x y : ℕ) (a : Instruction p K) :=
  a.pre.weighted v x y + y + a.post.weighted v x y

theorem Instruction.emit_cost (a : Instruction p K) (t j v x y : ℕ) :
    (a.emit t j).weighted v x y = a.cost v x y := by
  simp only [emit,Program.weighted,Program.weighted_reserve,Shared.Circuit.charge,cost]

/-- Each instruction writes its flag. The empty tail emits one identity. -/
theorem circuit_cost (t : ℕ) (as : List (Instruction p K)) (j v x y : ℕ) :
    (circuit t as j).weighted v x y = (as.map (Instruction.cost v x y)).sum + y := by
  induction as generalizing j with
  | nil => simp [circuit,Program.weighted,Shared.Circuit.charge]
  | cons a as ih =>
    rw [circuit,Program.weighted,Instruction.emit_cost,ih,List.map_cons,List.sum_cons,add_assoc]

/-- A visit computes the predicate and uncomputes it. The separate
flag write is counted in the frame, outside this sum. -/
def Cell.cost (v x y : ℕ) (a : Cell p K) :=
  a.before.weighted v x y + 2*a.test.weighted v x y + a.oracle.weighted v x y

private theorem forward_cost (a : Cell p K) (v x y : ℕ) :
    a.forward.cost v x y = a.cost v x y + y := by
  simp only [Cell.forward,Instruction.cost,Program.weighted,Cell.cost]
  ring

private theorem reverse_cost (a : Cell p K) (v x y : ℕ) :
    a.reverse.cost v x y = a.cost v x y + y := by
  simp only [Cell.reverse,Instruction.cost,Program.weighted,Cell.cost]
  ring

private theorem visits_cost (as : List (Cell p K)) (v x y : ℕ) :
    (as.map (fun a => a.cost v x y + y)).sum =
      (as.map (Cell.cost v x y)).sum + as.length*y := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,ih]
    ring

/-- Exact cost of both sweeps. The fixed gates outside the primitives are
the two flags per cell, the phase, the middle flag and two identities. -/
theorem Script.compile_cost (s : Script p K) (t v x y : ℕ) :
    (s.compile t).program.weighted v x y =
      s.boot.weighted v x y +
      2*((s.cells.map (Cell.cost v x y)).sum + s.decide.weighted v x y) +
      (2*s.cells.length + 4)*y := by
  simp only [compile,Program.weighted,Program.weighted_reserve,circuit_cost,instructions,
    List.map_append,List.map_map,Function.comp_def,List.map_cons,List.sum_append,List.sum_cons,
    forward_cost,reverse_cost,List.map_reverse,List.sum_reverse,visits_cost]
  simp only [middle,Instruction.cost,Program.weighted,Shared.Circuit.charge]
  ring

/-- A common bound on the number of leaves of each supplied primitive.
There is no assumption about the size of the compiled program. -/
structure Script.Small (s : Script p K) (r : ℕ) : Prop where
  boot : s.boot.leaves ≤ r
  decide : s.decide.leaves ≤ r
  cells : ∀ a ∈ s.cells, a.before.leaves ≤ r ∧ a.test.leaves ≤ r ∧ a.oracle.leaves ≤ r

theorem Script.compile_le (s : Script p K) (t : ℕ) {r : ℕ} (prims : s.Small r)
    {v x y : ℕ} (hv : v ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) :
    (s.compile t).program.weighted v x y ≤
      (8*s.cells.length+3)*r + (2*s.cells.length+4)*y := by
  have sum : (s.cells.map (Cell.cost v x y)).sum ≤ s.cells.length * (4*r) := by
    have step : ∀ z ∈ s.cells.map (Cell.cost v x y), z ≤ 4*r := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      obtain ⟨pre,test,post⟩ := prims.cells a ha
      have b := (a.before.weighted_le hv hx hy).trans pre
      have d := (a.test.weighted_le hv hx hy).trans test
      have o := (a.oracle.weighted_le hv hx hy).trans post
      unfold Cell.cost
      omega
    simpa only [List.length_map,smul_eq_mul] using List.sum_le_length_nsmul _ _ step
  rw [compile_cost]
  apply Nat.add_le_add_right
  have boot := (s.boot.weighted_le hv hx hy).trans prims.boot
  have dec := (s.decide.weighted_le hv hx hy).trans prims.decide
  exact (Nat.add_le_add boot (Nat.mul_le_mul_left 2 (Nat.add_le_add sum dec))).trans
    (by apply le_of_eq; ring)

/-- A single optional hit index is reused by the full monitor and its inverse. -/
theorem joint_bits (t : ℕ) (K : Type) [Fintype K] :
    Storage.bits (Joint t K) ≤ Nat.clog 2 (2*t+2) + Storage.bits K := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

/-- The caller supplies the public sizes and primitive prices. The compiler
sets the pass counts and the workspace, including the hit register. -/
def budget (b : Budget) (t r width : ℕ) : Budget :=
  { b with
    probes := t
    hashes := (8*t+3)*r
    shared := (8*t+3)*r
    localOps := (8*t+3)*r + (2*t+4)
    workspace := Nat.clog 2 (2*t+2) + width }

theorem Script.bounded (s : Script p K) (b : Budget) (r width : ℕ) {t : ℕ}
    (len : s.cells.length = t) (prims : s.Small r) (bits : Storage.bits K ≤ width) :
    Wire.BoundedMonitor (budget b t r width) (s.compile t) := by
  refine ⟨?_,fun h => ?_,fun h => ?_,(joint_bits t K).trans (Nat.add_le_add_left bits _)⟩
  · rw [Program.weighted_calls]
    simpa only [len,budget,Nat.mul_zero,Nat.add_zero] using
      s.compile_le t prims (v:=1) (x:=0) (y:=0) le_rfl (by decide) (by decide)
  · change ((s.compile t).program.lower h).charge 1 0 ≤ _
    rw [Program.weighted_lower]
    simpa only [len,budget,Nat.mul_zero,Nat.add_zero] using
      s.compile_le t prims (v:=0) (x:=1) (y:=0) (by decide) le_rfl (by decide)
  · change ((s.compile t).program.lower h).charge 0 1 ≤ _
    rw [Program.weighted_lower]
    simpa only [len,budget,Nat.mul_one] using
      s.compile_le t prims (v:=1) (x:=0) (y:=1) le_rfl (by decide) le_rfl

end Assembly
end
end Frodo.Security.SeedOnly
