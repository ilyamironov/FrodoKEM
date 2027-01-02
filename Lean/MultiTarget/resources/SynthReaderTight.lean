import SynthReaderRepeat

/-! Count each startup once, charge the selector passes according to the
two sweeps, and apply the fourfold detector cost only to ordinary probes.
Each terminal detector is evaluated twice. The private primitive operands
may vary across visits and amplification rounds. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout QuantumChallengeCell Control.Structural
open QuantumSparseStorage.SlotGates Wire Hardware NormalForm.BitCircuit
open Structural.Control StructPort.Route
open BitSparse.Packed (reserveSize)
open Source.Adaptive.Readout.Packed

namespace Bill

open private sum_le from SynthReaderBounds

def tightCycle (p : Profile) (w u c q n k t : ℕ) :=
  let s := reserveSize p w q k
  startup p (WideRead.span p w q s) +
    ((1+8*q)*(4*q))*pair p w u c q n + (8*q+2)*test p w u c q s t

def tightTime (p : Profile) (w u c q n k t r : ℕ) :=
  (2*r+1)*tightCycle p w u c q n k t

private theorem visits_tight (q b : ℕ) (f : Fin (Detector.count q) → Fin 4 → ℕ)
    (h : ∀ i j, f i j ≤ b) : visits q f ≤ (8*q+2)*b := by
  have probe (i : Fin (q+q)) : ∑ j, f i.castSucc j ≤ 4*b := sum_le _ (h i.castSucc)
  unfold visits
  refine (Nat.add_le_add (sum_le _ probe)
    (Nat.add_le_add (h (Fin.last (q+q)) 0) (h (Fin.last (q+q)) 1))).trans_eq ?_
  ring

section
variable [NeZero u] (w n k : ℕ) (z : Packet p u c) (ops : List (Source.Opcode p))
    (fit : ops.length ≤ q) (coin : Coins p t)

theorem sweeps_le (tariff : ℕ) :
    sweeps w n k z ops fit tariff ≤ startup p (WideRead.span p w q (reserveSize p w q k)) +
      ((1+8*q)*(4*q))*pair p w u c q n := by
  let B := (4*q)*pair p w u c q n
  have pass (a : Selector.Phase q) : sumPass w n z ops fit a tariff ≤ B :=
    sum_le _ (fun j => pair_le w n z ops fit a j tariff)
  have probes : (∑ i : Fin (q+q),
      (sumPass w n z ops fit (.inr (.inl i)) tariff + sumPass w n z ops fit (.inr (.inr i)) tariff)) ≤
      (q+q)*(B+B) :=
    sum_le _ (fun i => Nat.add_le_add (pass (.inr (.inl i))) (pass (.inr (.inr i))))
  refine Nat.add_le_add (startup_le p _ tariff)
    ((Nat.add_le_add (pass (.inl 0)) (Nat.mul_le_mul_left 2 probes)).trans_eq ?_)
  unfold B
  ring

theorem fullRun_tight (x : Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.A p))
    (y : Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.F p)) :
    fullRun w n k z ops fit coin x y ≤ tightCycle p w u c q n k t := by
  unfold fullRun tightCycle
  refine Nat.add_le_add (sweeps_le w n k z ops fit t) (visits_tight q _ _ ?_)
  exact fun i j => test_le w q (reserveSize p w q k) z ops fit i coin (x i j) (y i j)

theorem amplified_tight (r : ℕ)
    (x : Fin (2*r+1) → Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.A p))
    (y : Fin (2*r+1) → Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.F p)) :
    amplified w n k z ops fit coin r x y ≤ tightTime p w u c q n k t r :=
  sum_le _ (fun i => fullRun_tight w n k z ops fit coin (x i) (y i))

end

/-- Exact reduction of the previous upper bound, including at q = 0. -/
theorem saving (p : Profile) (w u c q n k t r : ℕ) :
    let s := reserveSize p w q k
    repeatedTime p w u c q n k t r = tightTime p w u c q n k t r +
      (2*r+1) * (3 * (startup p (WideRead.span p w q s) + ((1+8*q)*(4*q))*pair p w u c q n) +
        2 * test p w u c q s t) := by
  unfold repeatedTime tightTime tightCycle time
  dsimp only
  ring

theorem tight_le (p : Profile) (w u c q n k t r : ℕ) :
    tightTime p w u c q n k t r ≤ repeatedTime p w u c q n k t r := by
  rw [saving]
  exact Nat.le_add_right _ _

theorem tight_poly {P : ℕ → Profile} {W U C Q N K D R : ℕ → ℕ}
    (hr : Poly R) (htime : Poly fun i => time (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i)) :
    Poly fun i => tightTime (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i) (R i) :=
  (repeated_poly hr htime).of_le fun _ => tight_le _ _ _ _ _ _ _ _ _

end Bill

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
