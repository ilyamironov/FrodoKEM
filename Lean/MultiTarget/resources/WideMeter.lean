import BitStreamAdaptive

/-! A bit bound for the actual six generators. The pointwise bound
keeps machine states and times visible. The fixed-family corollary
takes its polynomial witness outside the size and input quantifiers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open BitBudget MatrixOracle.Streamed
namespace Meter
variable {U C W V : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  (b : Streamed.Target p U C V)

def total (i : ℕ) :=
  sz.users.machine.states + sz.users.time i +
  sz.caps.machine.states + sz.caps.time i +
  a.boundGen.machine.states + a.boundGen.time i +
  b.output.machine.states + b.output.time i +
  b.widthGen.machine.states + b.widthGen.time i +
  b.clockGen.machine.states + b.clockGen.time i

theorem poly : Poly (total a sz b) := by
  have x := (((Poly.const sz.users.machine.states).add sz.users.polynomial).add
    (Poly.const sz.caps.machine.states)).add sz.caps.polynomial
  have y := (((x.add (Poly.const a.boundGen.machine.states)).add a.boundGen.polynomial).add
    (Poly.const b.output.machine.states)).add b.output.polynomial
  exact (((y.add (Poly.const b.widthGen.machine.states)).add b.widthGen.polynomial).add
    (Poly.const b.clockGen.machine.states)).add b.clockGen.polynomial

theorem measured (i : ℕ) (cs : List ℕ)
    (bound : total a sz b i ≤ BitBudget.eval cs (BitContract.size (caps:=C) a i)) :
    Streamed.Machines sz a b cs i := by
  unfold total at bound
  constructor <;> constructor <;> omega

theorem term (c k s : ℕ) :
    BitBudget.eval (List.replicate k 0 ++ [c]) s = c*s^k := by
  induction k with
  | zero => simp [BitBudget.eval]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,BitBudget.eval,ih,pow_succ]
    ring

theorem fixed : ∃ cs, ∀ i, Streamed.Machines sz a b cs i := by
  obtain ⟨c,k,h⟩ := poly a sz b
  refine ⟨List.replicate k 0 ++ [c],fun i => measured a sz b i _ ?_⟩
  rw [term]
  have inc : i+1 ≤ BitContract.size (caps:=C) a i := by
    unfold BitContract.size BitContract.scale
    omega
  exact (h i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _))

def limit (s g : ℕ) := Bill.upper s ((2*s+2)*(16*s+12)+27*g)

theorem bit_bound (i l : ℕ) (hl : BitContract.Allowed (probes a i) l)
    (A : Oracle p) (v : PublicData p (U i) (C i)) (j : Fin (2^l)) (c : Coins p (b.bound i l)) :
    let cap := limit (BitContract.size (caps:=C) a i) (total a sz b i)
    setupTime sz a i + b.runTime (probes a i) i l j A v ≤ cap.time ∧
    setupSpace sz a i + b.allocated i (probes a i) l ≤ cap.space := by
  have machines := measured a sz b i [total a sz b i] (by simp [BitBudget.eval])
  have bound := Streamed.execution sz a b _ i l (Streamed.of_machines sz a b _ i machines)
    hl A v j c
  simp only [BitContract.ceiling,Streamed.allowance_eq,BitBudget.eval,Nat.mul_zero,Nat.add_zero] at bound
  exact bound

end Meter

end
end Frodo.Security.SeedOnly.UniformGate.Wide
