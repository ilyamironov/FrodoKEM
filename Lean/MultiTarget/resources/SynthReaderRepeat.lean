import SynthReaderBounds

/-! Reader and primitive costs under the visit multiplicities in
`Assembly.Script.compile_cost` and amplification. The forward and reverse
visits each compute and erase the detector. The middle test occurs twice.
Each detector occurrence receives its own private primitive operands.
The enclosing script pays separately for flag gates and for dispatch. -/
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

/-- Each ordinary test has four invocations. The terminal test uses
only the first two slots, even in a script with no ordinary tests. -/
def visits (q : ℕ) (f : Fin (Detector.count q) → Fin 4 → ℕ) :=
  (∑ i : Fin (q+q), ∑ j : Fin 4, f i.castSucc j) +
    (f (Fin.last (q+q)) 0 + f (Fin.last (q+q)) 1)

private theorem visits_le (q a b : ℕ) (f : Fin (Detector.count q) → Fin 4 → ℕ)
    (h : ∀ j, a + ∑ i, f i j ≤ b) : a + visits q f ≤ 4*b := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, Finset.sum_comm] at bound
  rw [Fin.sum_univ_castSucc (n:=q+q) (fun i => ∑ j, f i j),
    Fin.sum_univ_four (f (Fin.last (q+q)))] at bound
  unfold visits
  omega

def repeatedTime (p : Profile) (w u c q n k t r : ℕ) :=
  (2*r+1)*(4*time p w u c q n k t)

section
variable [NeZero u] (w n k : ℕ) (z : Packet p u c) (ops : List (Source.Opcode p))
    (fit : ops.length ≤ q) (coin : Coins p t)

def sweeps (tariff : ℕ) :=
  let s := reserveSize p w q k
  let b := Startup.batch p (WideRead.span p w q s)
  let run := fun a => sumPass w n z ops fit a tariff
  b.elapsed 0 + blockPhysical tariff (b.rows 0) +
    (run (.inl 0) + 2 * ∑ i : Fin (q+q), (run (.inr (.inl i)) + run (.inr (.inr i))))

def fullRun (x : Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.A p))
    (y : Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.F p)) :=
  sweeps w n k z ops fit t +
    visits q (fun i j => spentTest w k z ops fit coin (fun d => x d j) (fun d => y d j) i)

theorem fullRun_le (x : Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.A p))
    (y : Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.F p)) :
    fullRun w n k z ops fit coin x y ≤ 4*time p w u c q n k t := by
  unfold fullRun
  apply visits_le
  exact fun j => spent_le w n k z ops fit coin (fun d => x d j) (fun d => y d j)

variable (r : ℕ)
    (x : Fin (2*r+1) → Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.A p))
    (y : Fin (2*r+1) → Fin (Detector.count q) → Fin 4 → Bits (PackedDetector.F p))

def amplified :=
  ∑ j : Fin (2*r+1), fullRun w n k z ops fit coin (x j) (y j)

theorem amplified_le :
    amplified w n k z ops fit coin r x y ≤ repeatedTime p w u c q n k t r := by
  unfold amplified repeatedTime
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => fullRun_le w n k z ops fit coin (x j) (y j))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

end

theorem repeated_poly {P : ℕ → Profile} {W U C Q N K D R : ℕ → ℕ}
    (hr : Poly R) (htime : Poly fun i => time (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i)) :
    Poly fun i => repeatedTime (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i) (R i) :=
  (((Poly.const 2).mul hr).add (Poly.const 1)).mul ((Poly.const 4).mul htime)

end Bill

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
