import MonitorFullCosts

/-! A common scale for the monitor, setup, and compiler. All terms are
public functions of the family, its fixed generator machines, and the
iteration window. No packet contents or choices of coins enter the bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (ell : ℕ → ℕ) (j : ℕ)
local notation "Q" => a.uniform.time j
local notation "w" => placeWidth a sz j
local notation "wg" => placeWidth_gen a sz
local notation "driver" => printers a sz b
local notation "g" => AddressWire.Budget.g driver j
local notation "steps" => UniformGate.probes a
local notation "q₀" => paddedCalls a sz b j


/-- Public parameters of the input, arithmetic, and iteration. -/
def publicScale :=
  1 + j + AddressWire.Budget.input p (U j) (C j) + drawBits p (U j) (C j) +
    U j + C j + p.n + MatrixOracle.addressBits p + portWidth p +
    w + steps j + 2^(ell j)

/-- Printer and width generator clocks and transition-table sizes. -/
def controlScale :=
  g + (driver).uniform.withClock.1.machine.states + (wg).time j + (wg).machine.states +
    (driver).uniform.withClock.2.time j + (driver).uniform.withClock.2.machine.states

/-- Clocks and transition-table sizes of the three unary counters. -/
def setupScale :=
  sz.users.time j + sz.caps.time j + a.boundGen.time j +
    sz.users.machine.states + sz.caps.machine.states + a.boundGen.machine.states

def majorant := publicScale a sz ell j + controlScale a sz b j + setupScale a sz j

theorem majorant_covers :
    AddressWire.Budget.Covers driver wg steps (fun n => 2^(ell n)-1) j
      (majorant a sz b ell j) := by
  unfold majorant publicScale controlScale
  generalize hw : 2^(ell j) = window
  constructor <;> omega

theorem majorant_counters : Counters a sz j (majorant a sz b ell j) := by
  unfold majorant setupScale
  constructor <;> omega

theorem majorant_poly (h : Poly fun n => 2^(ell n)) :
    Poly (majorant a sz b ell) := by
  obtain ⟨hu',hc'⟩ := sz.polynomial
  have hi : Poly (fun i => AddressWire.Budget.input p (U i) (C i)) :=
    (inputSize_poly p hu' hc').add (hu'.mul (Poly.const _))
  have hp := (((((Poly.const 1).add Poly.size).add hi).add
    (drawBits_poly p hu' hc')).add hu').add hc'
  have hd := ((hp.add (Poly.const p.n)).add
    (Poly.const (MatrixOracle.addressBits p))).add (Poly.const (portWidth p))
  have hb : Poly (publicScale a sz ell) :=
    ((hd.add (placeWidth_poly a sz)).add (probes_poly a)).add h
  have ht := ((driver).uniform.withClock.1.polynomial.add (Poly.const (driver).uniform.withClock.1.machine.states)).add (wg).polynomial
  have hw : Poly (controlScale a sz b) :=
    ((ht.add (Poly.const (wg).machine.states)).add
      (driver).uniform.withClock.2.polynomial).add (Poly.const (driver).uniform.withClock.2.machine.states)
  have hk := (sz.users.polynomial.add sz.caps.polynomial).add a.boundGen.polynomial
  have hs : Poly (setupScale a sz) :=
    ((hk.add (Poly.const sz.users.machine.states)).add
      (Poly.const sz.caps.machine.states)).add (Poly.const a.boundGen.machine.states)
  exact (hb.add hw).add hs

/-- Both explicit costs are polynomials in the same public scale. -/
theorem majorant_costs (h : Poly fun n => 2^(ell n)) :
    (Poly fun n => 6516*(majorant a sz b ell n)^7) ∧
    (Poly fun n => 1004*(majorant a sz b ell n)^5) ∧
    ∀ n, fullTime a sz b ell n ≤ 6516*(majorant a sz b ell n)^7 ∧
      fullSpace a sz b ell n ≤ 1004*(majorant a sz b ell n)^5 := by
  have hM := majorant_poly a sz b ell h
  exact ⟨(Poly.const 6516).mul (hM.pow 7),(Poly.const 1004).mul (hM.pow 5),
    fun n => full_bounds a sz b n ell _ (majorant_covers a sz b ell n)
      (majorant_counters a sz b ell n)⟩

theorem majorant_modes :
    Poly (majorant a sz b (fun _ => 0)) ∧
    Poly (majorant a sz b (fun i => logWindow (steps i))) :=
  ⟨majorant_poly a sz b _ (Poly.const (2^0)),
    majorant_poly a sz b _ (window_poly (probes_poly a))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
