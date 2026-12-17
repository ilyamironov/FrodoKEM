import SecurityProofs.Quantum.Figure5.ScoreProgressTapes
import SecurityProofs.Quantum.RewindOccupancy

/-!
# One chosen-plaintext test for the adaptive parallel Figure 5 KEM

Preserve the shared expansion table when replacing all challenge messages
at once. The tester samples the left messages, prekeys, salts, fallback
values, key candidates and ordinary tables. Its only PKE input consists of
public keys and ciphertext bodies. The same public expansion is used in
the simulated decapsulation. The terminal address predicate can depend
on the two sampled secret tapes. The dummy execution itself cannot.
-/
namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Games Figure5Profile Figure5QuantumCPA QuantumPuncture QuantumDecapInstrument
open QuantumParallel.Shared QROM QuantumDecapInstrument.Sequence QuantumDecapInstrument.Aligned
open Figure5Expansion Figure5MixtureSecurity Figure5SharedExpansion StoppedClock
open Figure5MultiParallelCPA (MultiSecrets multiMarked saltBounded)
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

def clockGuess (p : Profile) (u cap : ℕ) : ℝ :=
  (1 + ((u*cap).choose 2 : ℝ)/Fintype.card (Salt p)) / Fintype.card (Field p)

/-- Pay the expected peak multiplicity of a salt, rather than a tail
probability at any fixed threshold. Works for a different clock on every
salt vector. -/
theorem mean_clock_guess {I : Type} [Fintype I] {q : ℕ} (pos : 0 < q)
    (C : (Slot u cap → Salt p) → Figure5ClockBlind.Clock I (Addr p) q) :
    mean (flat (Slot u cap → Salt p)) (fun salts =>
      mean (flat (MultiSecrets p u cap)) (fun h =>
        (C salts).success (multiMarked p salts h))) ≤ clockGuess p u cap := by
  let tag := fun _ : Slot u cap => ()
  have point (s : Slot u cap → Salt p) :
      mean (flat (MultiSecrets p u cap)) (fun h =>
        (C s).success (multiMarked p s h)) ≤ (Rewind.occupancy tag s : ℝ) / Fintype.card (Field p) := by
    have good : saltBounded (Rewind.occupancy tag s) s := by
      intro salt
      simpa only [Rewind.fiber, Prod.mk.injEq, true_and, tag] using
        Rewind.fiber_le_occupancy tag s ((), salt)
    rw [QuantumMultiSource.mean_flat_sum]
    exact Figure5ClockBlind.recovery_le _ s good (C s).tree (C s).input (C s).unit q (C s).fit pos
  refine (mean_mono _ (fun s _ => point s)).trans ?_
  rw [QuantumMultiSource.mean_flat_sum, ← Finset.sum_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have occ := Rewind.occupancy_mean tag (Salt p)
  have eq : (fun a b : Slot u cap => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Slot u cap)) := Subsingleton.elim _ _
  rw [eq] at occ
  simpa only [Slot,Fintype.card_prod,Fintype.card_fin] using occ

/-- A single left-or-right PKE challenge. All users share the branch
bit and expansion table. Only the public labels are returned. -/
def clockPkeView (base : Ietf.Primitives) (slots : Fin N ≃ Slot u cap)
    (z : Fin u → Ietf.Bytes 16) (sk : Fin u → Seed p) (se : Fin N → Seed p)
    (T : Table p) (m : Slot u cap → Field p) : PublicView p u N :=
  let pr := primitives p base T
  let o := AlgebraicIetf.ops p pr
  let pk := fun j => (Algebraic.pkeKeygen o (o.matrixSeed (z j)) (sk j)).1
  (pk, fun i => Algebraic.encrypt o (pk (slots i).1) (m (slots i)) (se i))

open private Figure5CoeffPKE.key_raw Figure5CoeffPKE.enc_raw from SecurityProofs.Figure5.CoeffPKE

/-- These labels are exactly the FrodoPKE public keys and ciphertexts,
including the case where some seeds coincide. -/
theorem clockPkeView_rows (base : Ietf.Primitives) (slots : Fin N ≃ Slot u cap)
    (z : Fin u → Ietf.Bytes 16) (sk : Fin u → Seed p) (se : Fin N → Seed p)
    (T : Table p) (m : Slot u cap → Field p) :
    clockPkeView base slots z sk se T m =
      let pk := truePublic base z (fun j => T .key (sk j))
      (pk, trueBody base (fun i => (slots i).1) (fun i => m (slots i)) pk (fun i => T .enc (se i))) := by
  let o := AlgebraicIetf.ops p (primitives p base T)
  have key : (fun j => (Algebraic.pkeKeygen o (o.matrixSeed (z j)) (sk j)).1) =
      truePublic base z (fun j => T .key (sk j)) := by
    funext j
    exact congrArg Prod.fst (Figure5CoeffPKE.key_raw p base T (sk j) (z j))
  let pk := truePublic base z (fun j => T .key (sk j))
  let publish : (Fin u → Pub p) → PublicView p u N := fun k =>
    (k, fun i => Algebraic.encrypt o (k (slots i).1) (m (slots i)) (se i))
  have body : (fun i => Algebraic.encrypt o (pk (slots i).1) (m (slots i)) (se i)) =
      trueBody base (fun i => (slots i).1) (fun i => m (slots i)) pk (fun i => T .enc (se i)) :=
    funext fun i => Figure5CoeffPKE.enc_raw p base T (pk (slots i).1) (m (slots i)) (se i)
  exact (congrArg publish key).trans (congrArg (Prod.mk pk) body)

/-- The tester does not receive either vector of expansion seeds, the
master coins for matrix generation, or the decoder matrix. Only the
simulator uses the public expansion, via the supplied primitives. -/
def clockPkeTest (pr : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (s : Slot u cap → Salt p) (fallback : Fin u → Field p)
    (keys : KeyTape p u cap) (g : G₁ p) (f : F p) (h : MultiSecrets p u cap)
    (x : PublicView p u N) : PMF Bool :=
  Figure5ClockBlind.terminalTest (clockFor A
    (fromLabels slots s x.1 x.2 fallback keys g f) pr D Q d ok) (multiMarked p s h) pos

/-- The terminal bit is implemented by sampling one position uniformly,
then executing that compiled reference. Its type certifies sparse growth
at most Q+d and at most d simulated decapsulations on any path. -/
theorem clockPkeTest_compiled (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (E : ClockCoins p u cap)
    (h : MultiSecrets p u cap) (T : Table p) (x : PublicView p u N)
    (no yes : Field p) (neq : no ≠ yes) :
    letI : Nonempty (Fin (2*Q+2*d)) := ⟨⟨0,pos⟩⟩
    Hybrid.win (clockPkeTest (primitives p base T) A D Q d ok pos slots
      E.salts E.fallback E.keys E.g E.f h x) =
    mean (flat (Fin (2*Q+2*d))) (fun i =>
      (referenceFor E slots A (fun _ => multiMarked p E.salts h) i.val no yes D Q d ok).eval base T x) := by
  rw [clockPkeTest, Figure5ClockBlind.terminalTest_win]
  exact public_clock_reference E slots A (fun _ => multiMarked p E.salts h) no yes neq
    D Q d ok pos base T x

/-- The test compares encryptions of its uniform left messages with
encryptions of zeros. All the public inputs use the same table as the
reference simulator, with no conditioning on distinct seeds. -/
def clockPkeBranch (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (b : Bool) : ℝ :=
  mean (flat (Outer p u cap)) fun r =>
    mean (flat (Fin u → Seed p)) fun sk =>
    mean (flat (Fin N → Seed p)) fun se =>
    mean (tableLaw p) fun T =>
    mean (flat (Slot u cap → Salt p)) fun s =>
    mean (flat (MultiSecrets p u cap)) fun h =>
      let E := outerClock r s
      let m := if b then h.1 else fun _ => Vector.replicate p.secBytes 0
      Hybrid.win (clockPkeTest (primitives p base T) A D Q d ok pos slots s
        E.fallback E.keys E.g E.f h
        (clockPkeView base slots E.matrixCoin sk se T m))

/-- Normalized CPA advantage, taking the absolute value only after
averaging the entire setup and all independent tapes. -/
def clockPkeAdv (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) : ℝ :=
  |clockPkeBranch base A D Q d ok pos slots true - clockPkeBranch base A D Q d ok pos slots false|

private theorem mean_le_const {α : Type} [Fintype α] (μ : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ a, f a ≤ c) : mean μ f ≤ c :=
  (mean_mono μ (fun a _ => h a)).trans_eq (const_mean μ c)

theorem clockPke_dummy (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) :
    clockPkeBranch base A D Q d ok pos slots false ≤ clockGuess p u cap := by
  unfold clockPkeBranch
  apply mean_le_const; intro r
  apply mean_le_const; intro sk
  apply mean_le_const; intro se
  apply mean_le_const; intro T
  simp only [clockPkeTest, Figure5ClockBlind.terminalTest_win, Bool.false_eq_true, ite_false]
  exact mean_clock_guess pos (fun s : Slot u cap → Salt p =>
    let E := outerClock r s
    let m := fun _ : Slot u cap => Vector.replicate p.secBytes 0
    clockFor A (E.publication slots (clockPkeView base slots E.matrixCoin sk se T m))
      (primitives p base T) D Q d ok)

theorem clockPke_real (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (neq : no ≠ yes) :
    expectedRecovery base A cap D Q d ok ≤ clockPkeBranch base A D Q d ok pos slots true := by
  apply (expectedRecovery_le_shared base A cap D Q d ok pos slots no yes neq).trans_eq
  let : Nonempty (Fin (2*Q+2*d)) := ⟨⟨0,pos⟩⟩
  let μ := flat (Fin (2*Q+2*d))
  unfold clockPkeBranch sharedClockScore sharedScore
  apply congrArg (mean (flat (Outer p u cap))); funext r
  simp_rw [mean_switch (flat (Fin (2*Q+2*d))) (flat (Fin u → Seed p)), mean_switch (flat (Fin (2*Q+2*d))) (flat (Fin N → Seed p)),
    mean_switch (flat (Fin (2*Q+2*d))) (tableLaw p)]
  simp_rw [mean_switch (flat (MultiSecrets p u cap)) (flat (Fin u → Seed p)),
    mean_switch (flat (MultiSecrets p u cap)) (flat (Fin N → Seed p)),
    mean_switch (flat (MultiSecrets p u cap)) (tableLaw p)]
  simp_rw [mean_switch (flat (Slot u cap → Salt p)) (flat (Fin u → Seed p)),
    mean_switch (flat (Slot u cap → Salt p)) (flat (Fin N → Seed p)),
    mean_switch (flat (Slot u cap → Salt p)) (tableLaw p)]
  apply congrArg (mean (flat (Fin u → Seed p))); funext sk
  apply congrArg (mean (flat (Fin N → Seed p))); funext se
  apply congrArg (mean (tableLaw p)); funext T
  apply congrArg (mean (flat (Slot u cap → Salt p))); funext s
  apply congrArg (mean (flat (MultiSecrets p u cap))); funext h
  let E := outerClock r s
  have eq := (clockPkeTest_compiled base A D Q d ok pos slots E h T
    (clockPkeView base slots E.matrixCoin sk se T h.1) no yes neq).symm
  let test := fun x : PublicView p u N => mean μ (fun i =>
    (referenceFor E slots A (fun _ => multiMarked p s h) i.val no yes D Q d ok).eval base T x)
  exact (congrArg test (clockPkeView_rows base slots E.matrixCoin sk se T h.1).symm).trans eq

/-- The real branch of the actual stopped tester is thus bounded using
one PKE advantage. The dummy term is independent of the shared table. -/
theorem expectedRecovery_le_pke (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (D Q d : ℕ) (ok : ∀ pk, Parallel.Fits (A.play pk) D Q d) (pos : 0 < 2*Q+2*d)
    (slots : Fin N ≃ Slot u cap) (no yes : Field p) (neq : no ≠ yes) :
    expectedRecovery base A cap D Q d ok ≤ clockPkeAdv base A D Q d ok pos slots + clockGuess p u cap := by
  apply (clockPke_real base A D Q d ok pos slots no yes neq).trans
  unfold clockPkeAdv
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add_right (clockPke_dummy base A D Q d ok pos slots) _)

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
