import MonitorLegacyCost
import BitStreamPoint

/-! Bound the complete preparation, parser and storage bill. The width
clock and the token clock are bounded by their actual unary writers.
The token clock enjoys an additional bound from serial expansion. -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

open BitBudget (Bill)
open BitContract (Allowed size)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire

private theorem arithmetic (b : Bill) {s M : ℕ}
    (pos : 1 ≤ M) (sm : s ≤ M) (len : b.Lengths s)
    (impl : b.Implementation ((2*s+2)*(16*s+12)+27*M))
    (clock : pass b.clock ≤ M) (width : b.wires ≤ M) :
    b.setupTime + (b.front + b.log + b.coins + b.localGates) ≤ 500*M^3 ∧
    b.localGates ≤ 58*M ∧ b.horner ≤ 89*M^5 ∧ b.space ≤ 480*M^5 := by
  rcases len with ⟨input,slots,draw,rows,rowCost,addr,field,port,probes,log,window⟩
  rcases impl with ⟨setup,aux,emit,memory,_,_⟩
  have h12 := Nat.pow_le_pow_right pos (show 1 ≤ 2 by decide)
  simp only [pow_one] at h12
  have h23 := Nat.pow_le_pow_right pos (show 2 ≤ 3 by decide)
  have h35 := Nat.pow_le_pow_right pos (show 3 ≤ 5 by decide)
  have h1 : (2*s+2)*(16*s+12)+27*M ≤ 139*M^2 := by
    have := Nat.mul_le_mul (show 2*s+2 ≤ 4*M by omega) (show 16*s+12 ≤ 28*M by omega)
    rw [show 4*M*(28*M) = 112*M^2 by ring] at this
    omega
  have tick : b.clock ≤ M := by unfold pass at clock; omega
  have token : b.token ≤ 38*M := by unfold Bill.token; omega
  have parseT := Nat.mul_le_mul tick (Nat.mul_le_mul_left 4 token)
  have parseS := Nat.mul_le_mul tick token
  have matrix := Nat.mul_le_mul (rows.trans sm) (rowCost.trans sm)
  have field3 := Nat.pow_le_pow_left (field.trans sm) 3
  have query : b.queries ≤ 2*M^2 := by
    apply (Nat.mul_le_mul (show 2*b.window-1 ≤ 2*M by omega) clock).trans
    exact le_of_eq (by ring)
  have seed : b.coins ≤ 4*M^3 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 query) (field.trans sm)).trans
      (le_of_eq (by ring))
  have hlocal : b.localGates ≤ 58*M := by unfold Bill.localGates; omega
  have hash : b.horner ≤ 89*M^5 := by
    have terms : 6*b.field^3 + 2*b.field^2 + 3*b.field ≤ 11*M^3 := by
      have := Nat.pow_le_pow_left (field.trans sm) 2
      omega
    have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 query) terms)
    rw [show 2*(2*(2*M^2)*(11*M^3)) = 88*M^5 by ring] at h
    unfold Bill.horner
    omega
  rw [show M*(4*(38*M)) = 152*M^2 by ring] at parseT
  rw [show M*(38*M) = 38*M^2 by ring] at parseS
  rw [←pow_two M] at matrix
  refine ⟨?_,hlocal,hash,?_⟩
  · unfold Bill.front
    omega
  · unfold Bill.space Bill.store Bill.unit
    omega

variable {U W C V : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    (m : Streamed.Target p U C V)

def radius (i : ℕ) := max (size (caps:=C) a i) (Streamed.meter sz a m i)

theorem setup_bound (i l M : ℕ) (hl : Allowed (probes a i) l)
    (h : radius a sz m i ≤ M) (hc : pass (m.clock i) ≤ M) :
    setupTime sz a i + (m.startup i l + rate p (probes a i) (V i)) ≤ 500*M^3 ∧
    rate p (probes a i) (V i) ≤ 58*M ∧ queryWork (m.bound i l) (bits p) ≤ 89*M^5 ∧
    setupSpace sz a i + m.space i (probes a i) l ≤ 480*M^5 := by
  obtain ⟨hs,hg⟩ := max_le_iff.mp h
  have pos : 1 ≤ M := by unfold pass at hc; omega
  have pay : Streamed.Machines sz a m [M] i := by
    rw [Streamed.meter_iff]
    simpa only [BitBudget.eval,mul_zero,add_zero] using hg
  have hw : V i ≤ M := by
    have wg := pay.width.2
    have out : V i ≤ m.widthGen.time i := by simpa using m.widthGen.length i ()
    simpa only [BitBudget.eval,mul_zero,add_zero] using out.trans wg
  have impl := Streamed.paid_mode sz a m _ i l (Streamed.of_machines sz a m _ _ pay)
  rw [Streamed.allowance_eq] at impl
  simp only [BitBudget.eval,mul_zero,add_zero] at impl
  exact arithmetic _ pos hs (Streamed.lengths sz a m i l hl) impl hc hw

/-- For the serial transducer one token costs at least 24 steps. The
scale includes the price of matrix registration even on the empty tape. -/
theorem pass_clock (s : MatrixOracle.Schedule p U C V) (i M : ℕ)
    (h : radius a sz (Streamed.Target.convert s) i ≤ M) :
    pass ((Streamed.Target.convert s).clock i) ≤ M := by
  obtain ⟨hs,hg⟩ := max_le_iff.mp h
  have hm : 14 ≤ M := by unfold size BitContract.scale rowPrice addressBits at hs; omega
  have ht : (Streamed.Target.convert s).output.time i ≤ M := by
    simp only [Streamed.meter,max_le_iff] at hg
    exact hg.2.1.2.2
  have he := Streamed.Target.expansion s i
  rw [he.2.1] at ht
  have cost := Nat.mul_le_mul_right (s.uniform.time i)
    (show 24 ≤ Demand.Binary.stride p + 1 by unfold Demand.Binary.stride; omega)
  rw [he.2.2,pass]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
