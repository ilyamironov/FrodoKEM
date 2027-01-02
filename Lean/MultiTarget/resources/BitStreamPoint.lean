import BitStreamAdaptive

/-! A pointwise bound computed from the actual inputs to the six counters.
No guessed coefficient list or polynomial premise is needed for a single
instance. The maximum is an independent input to the uniform bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit BitBudget
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}

open BitContract (size Allowed)
variable {users caps work wires : ℕ → ℕ} (s : Sizes users caps)
  (a : Source.Family p users work) (b : Target p users caps wires)

def meter (n : ℕ) :=
  max (max (max s.users.machine.states (s.users.time n))
           (max s.caps.machine.states (s.caps.time n)))
    (max (max (max a.boundGen.machine.states (a.boundGen.time n))
              (max b.output.machine.states (b.output.time n)))
         (max (max b.widthGen.machine.states (b.widthGen.time n))
              (max b.clockGen.machine.states (b.clockGen.time n))))

theorem meter_iff (cs : List ℕ) (n : ℕ) :
    Machines s a b cs n ↔ meter s a b n ≤ BitBudget.eval cs (size (caps:=caps) a n) := by
  simp only [meter,max_le_iff]
  exact ⟨fun h => ⟨⟨h.users,h.capsGen⟩,⟨h.sourceClock,h.emit⟩,h.width,h.targetClock⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2⟩⟩

def budget (S M : ℕ) := Bill.upper S ((2*S+2)*(16*S+12) + 27*M)

theorem computed (n : ℕ) :
    BitContract.ceiling (caps:=caps) a (allowance [meter s a b n]) n =
      budget (size (caps:=caps) a n) (meter s a b n) := by
  rw [BitContract.ceiling,allowance_eq]
  simp only [budget,BitBudget.eval,mul_zero,add_zero]

theorem pointwise (n l : ℕ) (h : Allowed (probes a n) l)
    (A : Oracle p) (z : PublicData p (users n) (caps n))
    (j : Fin (2^l)) (seed : Coins p (b.bound n l)) :
    let cap := budget (size (caps:=caps) a n) (meter s a b n)
    setupTime s a n + b.runTime (probes a n) n l j A z ≤ cap.time ∧
    setupSpace s a n + b.allocated n (probes a n) l ≤ cap.space := by
  rw [← computed]
  apply execution s a _ _ _ _ _ h A z j seed
  apply of_machines
  rw [meter_iff]
  simp [BitBudget.eval]

def Instance.peak (x : Instance) := meter x.sizes x.source x.target x.n

theorem measured_family (jobs : ℕ → Instance)
    (hs : Poly (fun i => (jobs i).length))
    (hm : Poly (fun i => (jobs i).peak)) :
    Poly (fun i => (jobs i).bill.time) ∧ Poly (fun i => (jobs i).bill.space) := by
  have two := Poly.const 2
  have g := (((two.mul hs).add two).mul (((Poly.const 16).mul hs).add
    (Poly.const 12))).add ((Poly.const 27).mul hm)
  have h (x : Instance) :
      x.bill.time ≤ (budget x.length x.peak).time ∧
      x.bill.space ≤ (budget x.length x.peak).space := by
    unfold Instance.peak Instance.length
    rw [← computed]
    apply prices _ _ _ _ _ _ _ x.valid
    apply of_machines
    rw [meter_iff]
    simp [BitBudget.eval]
  obtain ⟨ht,hb⟩ := Bill.upper_poly hs g
  exact ⟨ht.of_le (fun i => (h (jobs i)).1),hb.of_le (fun i => (h (jobs i)).2)⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
