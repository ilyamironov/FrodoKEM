import WidePrintTarget
import WideMeter
import WideCost

/-! Concrete bit bill for the digest initialization target. The three
output machines are charged by their compiled loops and not by a
hypothesis about the generator. This target only initializes the bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Wire
open UniformCircuit.Routine.Streaming.Box (Unary)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U C V W K : ℕ → ℕ}
    (a : Source.Family p U W) (sz : Sizes U C) (w : Unary W) (k : Unary K)

def sourceCost (i : ℕ) :=
  sz.users.machine.states + sz.users.time i +
  sz.caps.machine.states + sz.caps.time i +
  a.boundGen.machine.states + a.boundGen.time i

def limit (i : ℕ) := Wide.Meter.limit (BitContract.size (caps:=C) a i)
  (sourceCost a sz i + genPrice w sz.users k p i)

private theorem bound (m : Streamed.Target p U C V) (i l g : ℕ)
    (h : m.output.machine.states + m.clockGen.machine.states +
      m.output.time i + m.clockGen.time i + (m.widthGen.machine.states + m.widthGen.time i) ≤ g)
    (hl : BitContract.Allowed (probes a i) l)
    (A : Oracle p) (v : PublicData p (U i) (C i)) (j : Fin (2^l)) (c : Coins p (m.bound i l)) :
    let cap := Wide.Meter.limit (BitContract.size (caps:=C) a i) (sourceCost a sz i + g)
    setupTime sz a i + m.runTime (probes a i) i l j A v ≤ cap.time ∧
    setupSpace sz a i + m.allocated i (probes a i) l ≤ cap.space := by
  have measured := Wide.Meter.measured a sz m i [sourceCost a sz i + g] (by
    simp only [BitBudget.eval,Nat.mul_zero,Nat.add_zero,sourceCost,Wide.Meter.total]
    omega)
  have paid := Streamed.execution sz a m _ i l (Streamed.of_machines sz a m _ i measured)
    hl A v j c
  simp only [BitContract.ceiling,Streamed.allowance_eq,BitBudget.eval,Nat.mul_zero,Nat.add_zero] at paid
  exact paid

theorem execution (i l : ℕ) (hl : BitContract.Allowed (probes a i) l)
    (A : Oracle p) (v : PublicData p (U i) (C i)) (j : Fin (2^l))
    (c : Coins p ((target (C:=C) w sz.users k p).bound i l)) :
    let m := target (C:=C) w sz.users k p
    let cap := limit a sz w k i
    setupTime sz a i + m.runTime (probes a i) i l j A v ≤ cap.time ∧
    setupSpace sz a i + m.allocated i (probes a i) l ≤ cap.space :=
  bound a sz (target w sz.users k p) i l _ (measurement w sz.users k i) hl A v j c

theorem raw_bits (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    ((target w sz.users k p).raw i A v).length ≤
      Wide.encodedBound p (region p (U i) (W i) (K i)) (portWidth p + U i*(fieldWidth p+8)) := by
  let m := target (C:=C) w sz.users k p
  rw [Streamed.Target.raw_eq]
  exact Wide.encoded_le (init (m.packet i A v) (W i) (K i)) _
    (init_cost (m.packet i A v) (W i) (K i) 0).2.1

section
open MatrixOracle.Packed.Diagonal (Good)
variable {P : ℕ → Profile} {N S G : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}
    {f : ∀ i, Unary (X i)} {g : ∀ i, Unary (Y i)} {h : ∀ i, Unary (Z i)}

theorem limit_poly (hp : Poly fun i => portWidth (P i))
    (ha : Good N f) (hb : Good N g) (hk : Good N h) (hs : Poly S) (hg : Poly G) :
    let cap := fun i => Wide.Meter.limit (S i) (G i + genPrice (f i) (g i) (h i) (P i) (N i))
    (Poly fun i => (cap i).time) ∧ (Poly fun i => (cap i).space) := by
  have cost := hg.add (generator_poly hp ha hb hk)
  have two := Poly.const 2
  have fixed := ((two.mul hs).add two).mul (((Poly.const 16).mul hs).add (Poly.const 12))
  exact BitBudget.Bill.upper_poly hs (fixed.add ((Poly.const 27).mul cost))
end

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print
