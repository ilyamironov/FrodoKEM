import MonitorLegacyCost

/-! Separate local work from actual calls on a parsed legacy tape.
A local gate is never charged for private polynomial evaluation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

private theorem separate {K : Type} [Fintype K] (u : Program p K) (x y z : ℕ) :
    u.weighted x y z = u.weighted x y 0 + u.weighted 0 0 1 * z := by
  induction u with
  | block a =>
    simp only [Program.weighted,Shared.Circuit.price,Shared.classicalWork,
      mul_zero,add_zero,zero_add,mul_one]
  | lookup => simp only [Program.weighted,zero_mul,add_zero]
  | seq a b ha hb =>
    rw [Program.weighted, Program.weighted, Program.weighted, ha, hb, add_mul]
    omega
  | inverse _ ih => exact ih

private theorem direct (t q : ℕ) (gs : List (Op p (w+1))) :
    blockPhysical q gs ≤ (block gs).weighted (queryWork q (bits p)) 1 (rate p t w) := by
  have pos : 1 ≤ rate p t w := by unfold rate localRate; omega
  induction gs with
  | nil => exact pos
  | cons g gs ih =>
    rw [block,Program.weighted]
    simp only [blockPhysical,List.map_cons,List.sum_cons,add_assoc] at ih ⊢
    refine Nat.add_le_add ?_ ih
    cases g with
    | localGate g => exact (g.price _).1.trans (Nat.le_add_right _ _)
    | shared => exact le_rfl
    | tap | drive => exact pos
    | privateHash => exact hash_cost p q

private theorem reversed (t q : ℕ) (gs : List (Op p (w+1))) :
    blockPhysical q gs ≤ (block gs.reverse).weighted (queryWork q (bits p)) 1 (rate p t w) := by
  simpa only [blockPhysical,List.map_reverse,List.sum_reverse] using direct t q gs.reverse

private theorem visits (t q : ℕ) (xs : List (Segment p (w+1))) :
    (xs.map (Segment.physical q)).sum ≤
      ((xs.reverse.map Segment.emit).map
        (Assembly.Cell.cost (queryWork q (bits p)) 1 (rate p t w))).sum := by
  simp only [List.map_reverse,List.sum_reverse]
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (reversed t q x.pre)
      (Nat.mul_le_mul_left _ (reversed t q x.test))) (reversed t q x.post)) ih

private theorem reader (t q : ℕ) (s : Reader p w) :
    s.physical q ≤ (s.script.compile t).program.weighted (queryWork q (bits p)) 1 (rate p t w) := by
  rw [Assembly.Script.compile_cost]
  have h := UniformGate.elementary t (UniformGate.binary p (w+1) (initial p _)) true
  have flag : flagRate t (portWidth p+(w+1)) ≤ rate p t w := Nat.le_add_left _ _
  have x := Nat.mul_le_mul_left (2*s.probes.length+1) (h.2.2.1.trans flag)
  have y := h.2.1.trans flag
  have e : 1 ≤ rate p t w := by unfold rate localRate; omega
  have d : (2*s.probes.length+4)*rate p t w =
      (2*s.probes.length+1)*rate p t w + 3*rate p t w := by ring
  have a := Nat.add_le_add (reversed t q s.boot)
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (visits t q s.probes) (reversed t q s.tail)))
  have b : s.script.cells.length = s.probes.length := by
    simp only [Reader.script,List.length_map,List.length_reverse]
  rw [b]
  dsimp only [Reader.physical,Reader.script]
  omega

/-- The local allowance removes both types of oracle call from the
leaf count. The final term pays for both reflections per iteration. -/
theorem physical_split (t w q j : ℕ) (xs : List (Token p)) :
    let u := ((parse w xs).compile t).program
    physical w t q j xs ≤ (2*j+1) *
      (u.weighted (queryWork q (bits p)) 1 0 +
        (pass xs.length - u.weighted 1 1 0)*rate p t w) + 2*j*rate p t w := by
  intro u
  let s := xs.foldl Reader.step ({} : Reader p w)
  have leaves : u.weighted 1 1 0 + u.weighted 0 0 1 ≤ pass xs.length := by
    have h : u.weighted 1 1 1 ≤ _ := pass_bound w t xs
    rwa [separate, mul_one] at h
  have local_le : u.weighted 0 0 1 ≤ pass xs.length - u.weighted 1 1 0 := by omega
  have h := UniformGate.elementary t (UniformGate.binary p (w+1) (initial p _)) false
  have flag : flagRate t (portWidth p+(w+1)) ≤ rate p t w := Nat.le_add_left _ _
  have step : s.physical q ≤ u.weighted (queryWork q (bits p)) 1 (rate p t w) := reader t q s
  rw [separate] at step
  rw [show 2*j*rate p t w = j*(rate p t w + rate p t w) by ring]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (step.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ local_le) _)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h.2.1.trans flag) (h.1.trans flag)))

end
end Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
