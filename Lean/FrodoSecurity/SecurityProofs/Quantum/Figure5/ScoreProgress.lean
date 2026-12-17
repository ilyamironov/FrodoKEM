import SecurityProofs.Quantum.Figure5.ScoreProgressTapes

/-! A mixed seeded-design test for the adaptive Figure 5 source. All outer
coins and both secret tapes are sampled *inside* each test. This avoids a
hardness hypothesis conditioned on an arbitrary fixed matrix seed list. -/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5Expansion Figure5MixtureSecurity Figure5SharedExpansion StoppedClock
open Figure5MultiParallelCPA (MultiSecrets multiMarked)
open Figure5SharedRows.Seeded (truePublic trueBody event)
open SHAKEMatrix (flat)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite
set_option maxRecDepth 8000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {p : Profile} {W : Type} [Fintype W] [LinearOrder (Derive p)] {n u cap N : ℕ}
open private Figure5QuantumCPA.atom_bind from SecurityProofs.Quantum.Figure5.QuantumRecovery
open private Figure5SharedExpansion.seededKernel_true from SecurityProofs.Quantum.Figure5.ExpansionTransfer.SharedSeeded

/-- First couple the ordinary stopped clock to the real seeded labels.
The coupling cost is independent of the test's public auxiliary coins. -/
private theorem shared_le_real (E : ClockCoins p u cap) (slots : Fin N ≃ Slot u cap)
    (A : Parallel.Strategy p W n u) (h : MultiSecrets p u cap) (no yes : Field p)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (base : Ietf.Primitives) :
    sharedClockScore E slots A h no yes D Q d ok pos base ≤
    sharedClockLoss p u N Q d +
      Hybrid.win (mixedClockTest E slots A h no yes D Q d ok pos base true true) := by
  let : Nonempty (Fin (2*Q+2*d)) := ⟨⟨0,pos⟩⟩
  let μ := flat (Fin (2*Q+2*d))
  let R := fun i : Fin (2*Q+2*d) =>
    referenceFor E slots A (fun _ => multiMarked p E.salts h) i.val no yes D Q d ok
  let recv := fun j => (slots j).1
  let msg := fun j => h.1 (slots j)
  let publish := fun (rk : Fin u → Row p .key) (re : Fin N → Row p .enc) =>
    let pk := truePublic base E.matrixCoin rk
    (pk,trueBody base recv msg pk re)
  have real (i : Fin (2*Q+2*d)) :
      Hybrid.win (event base E.matrixCoin recv msg (seededKernel (R i) base) true true) =
      independentScore (R i) base publish := by
    rw [Figure5SharedRows.Seeded.real_eq_raw]
    unfold Hybrid.win independentScore
    simp only [Figure5QuantumCPA.atom_bind]
    apply congrArg (mean (Hybrid.inds u (fun _ => Figure5SharedRows.rowLaw p .key))); funext rk
    apply congrArg (mean (Hybrid.inds N (fun _ => Figure5SharedRows.rowLaw p .enc))); funext re
    exact Figure5SharedExpansion.seededKernel_true (R i) base _ _
  have test :
      Hybrid.win (mixedClockTest E slots A h no yes D Q d ok pos base true true) =
        mean μ (fun i => independentScore (R i) base publish) := by
    unfold mixedClockTest Hybrid.win
    rw [Figure5QuantumCPA.atom_bind]
    exact congrArg (mean μ) (funext real)
  have step (i : Fin (2*Q+2*d)) : sharedScore (R i) base publish ≤
      sharedClockLoss p u N Q d + independentScore (R i) base publish :=
    sub_le_iff_le_add.mp ((le_abs_self _).trans (shared_to_independent (R i) base publish))
  have avg := mean_mono μ fun i _ => step i
  rw [mean_add,const_mean] at avg
  rw [test]
  exact avg

/-- One tester, with its own uniformly selected clock stop. Its three relevant
worlds use (real key, real ciphertext), (uniform key, real ciphertext), and
(uniform key, uniform ciphertext) seeded labels, respectively. -/
def sourceClockTest (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (k e : Bool) : PMF Bool :=
  (flat (Outer p u cap)).bind fun r =>
  (flat (Slot u cap → Salt p)).bind fun s =>
  (flat (MultiSecrets p u cap)).bind fun h =>
    mixedClockTest (outerClock r s) slots A h no yes D Q d ok pos base k e

theorem sourceClockTest_win (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (k e : Bool) :
    Hybrid.win (sourceClockTest base A D Q d ok pos slots no yes k e) =
    mean (flat (Outer p u cap)) (fun r =>
      mean (flat (Slot u cap → Salt p)) (fun s =>
      mean (flat (MultiSecrets p u cap)) (fun h =>
        Hybrid.win (mixedClockTest (outerClock r s) slots A h no yes D Q d ok pos base k e)))) := by
  simp only [sourceClockTest,Hybrid.win,Figure5QuantumCPA.atom_bind]

/-- Absolute values are taken after averaging all tapes, including the
uniform master seeds, and not just the random clock stop. -/
def sourceClockAdv (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) : ℝ :=
  let score := fun k e => Hybrid.win (sourceClockTest base A D Q d ok pos slots no yes k e)
  |score true true-score false true| + |score false true-score false false|

/-- Blind-guessing and salt-multiplicity costs, noise-table coupling, and
the two global seeded-design advantages for one adaptive execution. -/
def sourceClockCost (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (η : ℕ) : ℝ :=
  (η:ℝ)/Fintype.card (Field p) + (((u*cap).choose (η+1):ℕ):ℝ)/(Fintype.card (Salt p):ℝ)^η +
    sharedClockLoss p u N Q d + sourceClockAdv base A D Q d ok pos slots no yes

theorem expectedRecovery_le_seeded (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (cap D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (neq : no ≠ yes) (η : ℕ) :
    expectedRecovery base A cap D Q d ok ≤ sourceClockCost base A D Q d ok pos slots no yes η := by
  let μ := flat (Outer p u cap)
  let ν := flat (Slot u cap → Salt p)
  let ξ := flat (MultiSecrets p u cap)
  let test := sourceClockTest base A D Q d ok pos slots no yes
  let price := (η:ℝ)/Fintype.card (Field p) +
    (((u*cap).choose (η+1):ℕ):ℝ)/(Fintype.card (Salt p):ℝ)^η
  have real : expectedRecovery base A cap D Q d ok ≤
      sharedClockLoss p u N Q d + Hybrid.win (test true true) := by
    apply (expectedRecovery_le_shared base A cap D Q d ok pos slots no yes neq).trans
    have h := mean_mono μ (fun r _ => mean_mono ν (fun s _ => mean_mono ξ (fun t _ =>
      shared_le_real (outerClock r s) slots A t no yes D Q d ok pos base)))
    simp only [mean_add,const_mean] at h
    rw [sourceClockTest_win]
    exact h
  have ideal : Hybrid.win (test false false) ≤ price := by
    rw [sourceClockTest_win]
    apply le_trans _ (const_mean μ price).le
    apply mean_mono; intro r _
    let zero : Slot u cap → Salt p := fun _ => Vector.replicate p.saltBytes 0
    exact mixedClockTest_ideal_mean (outerClock r zero) slots A no yes neq η D Q d ok pos base
  have diff : Hybrid.win (test true true) - Hybrid.win (test false false) ≤
      sourceClockAdv base A D Q d ok pos slots no yes :=
    (le_abs_self _).trans (abs_sub_le _ (Hybrid.win (test false true)) _)
  change _ ≤ price + sharedClockLoss p u N Q d + _
  linarith only [real,ideal,diff]

/-- Adaptive source reduction for fixed Gen. One clock on all challenge
slots, with measured decapsulation. The only alignment parameter is local
to a public batch; there is no game- or distribution-matching hypothesis. -/
theorem source_cca_bound_by_seeded_clock_of_batch (base : Ietf.Primitives)
    (A : Parallel.Strategy p W n u) (cap D Q d : ℕ)
    (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (align : ∀ C : MonitorSetup p u cap, LocalAlignment (W:=W) (n:=n) C)
    (w : Parallel.Work p W n) (slots : Fin (u*cap) ≃ Slot u cap)
    (no yes : Field p) (neq : no ≠ yes) (η : ℕ) :
    |source base A cap true - source base A cap false| ≤
      4 * Real.sqrt (((D:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*sourceClockCost base A D Q d ok pos slots no yes η) +
      duplicateKeyMass p base u + (u.choose 2 : ℝ) / Fintype.card (Field p) +
      2 * QuantumDecapInstrument.MeasuredComparison.jointBranchLoss p u (2*Q+Q+u*cap) d +
      2 * ((u*cap:ℕ):ℝ) * issueCost p (2*Q+d+u*cap) + Figure5ProspectiveCollision.tapeBudget p u cap := by
  have h := expectedRecovery_le_seeded base A cap D Q d ok pos slots no yes neq η
  have t := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((D:ℝ)+d)*((2*Q+2*d:ℕ):ℝ))
  apply (source_cca_bound_by_clock_of_batch base A cap D Q d ok pos align w).trans
  gcongr

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
