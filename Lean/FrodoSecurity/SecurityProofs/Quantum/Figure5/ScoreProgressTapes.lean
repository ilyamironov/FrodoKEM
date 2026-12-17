import SecurityProofs.Quantum.Figure5.SourceClockBound
import SecurityProofs.Quantum.Figure5.HonestClockScore
import SecurityProofs.Quantum.Figure5.ClockLWEBound

/-! Average the actual registered source without conditioning on a good tape.
The only pointwise enlargement keeps both the salt and the message or prekey
and discards the digest or ciphertext-body restriction. -/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Games Figure5Profile Figure5QuantumCPA QuantumPuncture QuantumDecapInstrument
open QuantumParallel.Shared QROM QuantumDecapInstrument.Sequence QuantumDecapInstrument.Aligned
open Figure5Expansion Figure5MixtureSecurity Figure5SharedExpansion StoppedClock
open Figure5MultiParallelCPA (MultiSecrets multiMarked)
open Figure5SharedRows.Seeded (truePublic trueBody)
open Figure5MeasuredCCA (mean_switch)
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
open private Figure5MeasuredMulti.zeroSlot from SecurityProofs.Quantum.Figure5.MeasuredMulti
open private Figure5MeasuredCCA.avg_pair from SecurityProofs.Quantum.Figure5.MeasuredPublic
open private Figure5QuantumCPA.mean_bind Figure5QuantumCPA.mean_pure from SecurityProofs.Quantum.Figure5.QuantumRecovery
open private Samples
  sampleLaw
  from SecurityProofs.Quantum.Figure5.SourceClockBound
open private startState
  from SecurityProofs.Quantum.Figure5.SourcePoint

/-- The master seeds, fallback keys, public tables G₁ and F, and independent
candidate keys. The salt and the two secret tapes will be sampled separately. -/
abbrev Outer (p : Profile) (u cap : ℕ) :=
  (Fin u → Ietf.Bytes 16 × Field p) × G₁ p × F p × KeyTape p u cap

def outerClock (r : Outer p u cap) (salts : Slot u cap → Salt p) : ClockCoins p u cap :=
  ⟨fun i => (r.1 i).1, fun i => (r.1 i).2, salts, r.2.2.2, r.2.1, r.2.2.1⟩

private abbrev Raw (p : Profile) (u cap : ℕ) :=
  (Fin u → KeyCoins p) × G₁ p × CoreTape p u cap × F p × KeyTape p u cap

private abbrev Split (p : Profile) (u cap N : ℕ) :=
  Outer p u cap × (Slot u cap → Salt p) × MultiSecrets p u cap × (Fin u → Seed p) × (Fin N → Seed p)

private def assemble (slots : Fin N ≃ Slot u cap) (r : Outer p u cap) (s : Slot u cap → Salt p)
    (h : MultiSecrets p u cap) (sk : Fin u → Seed p) (se : Fin N → Seed p) : Raw p u cap :=
  (fun j => (sk j,r.1 j), r.2.1, fun i => ((h.1 i,s i),se (slots.symm i),h.2 i), r.2.2)

private def splitEquiv (slots : Fin N ≃ Slot u cap) : Split p u cap N ≃ Raw p u cap where
  toFun x := assemble slots x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  invFun x :=
    ((fun j => (x.1 j).2,x.2.1,x.2.2.2),fun i => (x.2.2.1 i).1.2,
     (fun i => (x.2.2.1 i).1.1,fun i => (x.2.2.1 i).2.2),
     fun j => (x.1 j).1,fun i => (x.2.2.1 (slots i)).2.1)
  left_inv x := by simp only [assemble,Equiv.symm_apply_apply]
  right_inv x := by simp only [assemble,Equiv.apply_symm_apply]

private def rawSample (x : Raw p u cap) (T : Table p) : Samples p u cap :=
  (x.1,T,x.2)

/-- Rearrangement is an unconditional bijection. In particular neither
expansion seed vector here is sampled without replacement. -/
private theorem split_mean (slots : Fin N ≃ Slot u cap) (K : Samples p u cap → ℝ) :
    mean (sampleLaw p u cap) K =
    mean (flat (Outer p u cap)) (fun r =>
      mean (flat (Slot u cap → Salt p)) (fun s =>
      mean (flat (MultiSecrets p u cap)) (fun h =>
      mean (flat (Fin u → Seed p)) (fun sk =>
      mean (flat (Fin N → Seed p)) (fun se =>
      mean (tableLaw p) (fun T => K (rawSample (assemble slots r s h sk se) T))))))) := by
  trans mean (flat (Raw p u cap)) (fun x => mean (tableLaw p) (fun T => K (rawSample x T)))
  · simp only [sampleLaw,Figure5QuantumCPA.mean_bind,Figure5QuantumCPA.mean_pure,
      Raw,Figure5MeasuredCCA.avg_pair,rawSample]
    simp_rw [mean_switch (tableLaw p) (flat (G₁ p)),mean_switch (tableLaw p) (flat (CoreTape p u cap)),
      mean_switch (tableLaw p) (flat (F p)),mean_switch (tableLaw p) (flat (KeyTape p u cap))]
  · rw [←SHAKEMatrix.flat_equiv (splitEquiv (p:=p) slots)]
    simp only [PMF.map,Function.comp_apply,Figure5QuantumCPA.mean_bind,Figure5QuantumCPA.mean_pure,
      Split,Figure5MeasuredCCA.avg_pair]
    rfl

/-- Fix all coins and the shared table. Replacing the marks by a superset
increases the score of the *same* unmonitored recovery run. -/
private theorem honest_le (base : Ietf.Primitives) (T : Table p) (slots : Fin N ≃ Slot u cap)
    (coins : Fin u → KeyCoins p) (tape : Tape p u cap) (core : CoreTape p u cap)
    (f : F p) (g : G₁ p) (z : KeyTape p u cap) (A : Parallel.Strategy p W n u)
    (no yes : Field p) (neq : no ≠ yes)
    (D Q d : ℕ) (fits : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d) :
    letI : Nonempty (Fin (2*Q+2*d)) := ⟨⟨0,pos⟩⟩
    let pr := primitives p base T
    let cfg := generate pr coins tape g f
    let E := clockCoins coins core f g z
    let M := multiMarked p E.salts (fun i => (core i).1.1,fun i => (core i).2.2)
    referenceSuccess A (programmedSetup pr cfg core f z) D Q d fits ≤
      mean (flat (Fin (2*Q+2*d))) (fun i =>
        (referenceFor E slots A (fun _ => M) i.val no yes D Q d fits).eval base T
          (honestView base T slots coins core)) := by
  intro pr cfg E M
  let S := programmedSetup pr cfg core f z
  let C := referenceClock A S D Q d fits
  have marks : S.analysis.marks ⊆ M := by
    have sub := Figure5ClockBlind.actual_marks_subset S.cfg core S.c (fun _ => rfl)
    refine Finset.Subset.trans ?_ sub
    apply Eq.subset
    change Figure5BatchAddressClock.typedMarks
      (Finset.univ.image (coreAddress S.cfg core))
      (Finset.univ.image (fun i => ((S.c i).1,(S.c i).2,(core i).2.2))) = _
    congr 2 <;> exact Subsingleton.elim _ _
  have pubs : (honestView base T slots coins core).1 = S.cfg.pubs :=
    congrArg Published.pub (fromLabels_shared base T slots coins tape core g f z)
  have init : changeIso (X:=Derive p) (Y:=Pair p) (Z:=Wire p W n) C.input =
      uniformTable (X:=Derive p) (Y:=Pair p) (Z:=Wire p W n)
        (Figure5MeasuredCCA.fresh (A.initial (honestView base T slots coins core).1)) := by
    rw [pubs]
    simp only [C,referenceClock,startState,changeIso_apply,Figure5MeasuredCompiler.change_twice_ket]
    rfl
  have eq := honest_reference_score base T slots coins tape core f g z A (fun _ => M) no yes neq
    D Q d fits pos C.input C.unit init
  have h : C.success S.analysis.marks ≤ C.success M :=
    Finset.sum_le_sum_of_subset_of_nonneg marks (fun _ _ _ => ENNReal.toReal_nonneg)
  apply h.trans_eq
  simp only [pubs] at eq
  exact eq

/-- The same shared-table test obtained by splitting the original source
tapes. The uniform stop moves across both seed vectors and the shared table,
but none of their collisions is removed. -/
theorem expectedRecovery_le_shared (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (cap D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0<2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (neq : no ≠ yes) :
    expectedRecovery base A cap D Q d ok ≤
    mean (flat (Outer p u cap)) (fun r =>
      mean (flat (Slot u cap → Salt p)) (fun s =>
      mean (flat (MultiSecrets p u cap)) (fun h =>
        sharedClockScore (outerClock r s) slots A h no yes D Q d ok pos base))) := by
  let : Nonempty (Fin (2*Q+2*d)) := ⟨⟨0,pos⟩⟩
  unfold expectedRecovery
  rw [split_mean slots]
  apply mean_mono; intro r _
  apply mean_mono; intro s _
  apply mean_mono; intro h _
  unfold sharedClockScore sharedScore
  simp_rw [mean_switch (flat (Fin (2*Q+2*d))) (flat (Fin u → Seed p)),mean_switch (flat (Fin (2*Q+2*d))) (flat (Fin N → Seed p)),
    mean_switch (flat (Fin (2*Q+2*d))) (tableLaw p)]
  apply mean_mono; intro sk _
  apply mean_mono; intro se _
  apply mean_mono; intro T _
  let x := assemble slots r s h sk se
  have step := honest_le base T slots x.1 (fun _ _ => Figure5MeasuredMulti.zeroSlot p)
    x.2.2.1 x.2.2.2.1 x.2.1 x.2.2.2.2 A no yes neq D Q d ok pos
  apply step.trans_eq
  have seed (i : Fin N) : (x.2.2.1 (slots i)).2.1 = se i := by
    exact congrArg se (slots.symm_apply_apply i)
  unfold honestView
  simp only [seed]
  rfl

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
