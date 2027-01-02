import MonitorShared
import MonitorSample
import MonitorPrice

/-! A single budget covers the required private evaluations and the
remaining shared queries. Local gates do not contribute to either count.
The amplifier visits the same selected code on each pass. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w t : ℕ}

private theorem at_most_one (g : AddressWire.Instr p w) :
    g.lower.weighted 1 0 0 + g.lower.weighted 0 1 0 ≤ 1 := by
  cases g with
  | legacy op =>
    rw [AddressWire.Instr.lower,Program.weighted_reserve,Program.weighted_reserve]
    cases op <;> first | exact le_rfl | exact Nat.zero_le _
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem engine_calls (xs : List (AddressWire.Instr p w)) (coin : Coins p t) :
    (AddressWire.run xs).calls + (AddressWire.compile coin xs).queries ≤ xs.length := by
  rw [Program.weighted_calls,AddressWire.queries]
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [AddressWire.run,Program.weighted,Program.weighted,List.length_cons]
    have := at_most_one x
    omega

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (i : ℕ) (z : Packet p (U i) (C i)) (coin : Coins p t)
local notation "Q" => a.uniform.time i
local notation "cb" => Program.calls (AddressWire.run (b.code i z))
local notation "sb" => Shared.Circuit.queries (AddressWire.compile coin (b.code i z))
local notation "tickClock" => b.print.uniform.time i

/-- Each address instruction is counted at most once. The capacity
formula includes the independent cost of the detectors. -/
theorem joint_count (j : ℕ) :
    capacity Q (U i) cb j + ((actual a sz b i z coin).execute j).queries =
      capacity Q (U i) (cb + sb) j := by
  rw [shared_trial]
  unfold capacity
  ring

theorem joint_clock (j : ℕ) :
    capacity Q (U i) cb j + ((actual a sz b i z coin).execute j).queries ≤
      capacity Q (U i) (tickClock / 2) j := by
  have bound : cb + sb ≤ tickClock / 2 := by
    have h := engine_size a sz b i z
    have g := engine_calls (b.code i z) coin
    omega
  rw [joint_count]
  unfold capacity
  gcongr

theorem joint_clock_poly (R : ℕ → ℕ) (hr : Poly R) :
    Poly (fun j => capacity (a.uniform.time j) (U j) (b.print.uniform.time j / 2) (R j)) := by
  have hu' := sz.polynomial.1
  have hq := a.uniform.polynomial
  have print : Poly (fun j => b.print.uniform.time j / 2) :=
    b.print.uniform.polynomial.of_le (fun _ => Nat.div_le_self _ _)
  have two := Poly.const 2
  have one := Poly.const 1
  have eight := (Poly.const 8).mul hq
  exact ((two.mul hr).add one).mul
    ((((one.add eight).mul ((Poly.const 4).mul hq)).mul print).add
      ((eight.add two).mul ((two.mul hu').add one)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
