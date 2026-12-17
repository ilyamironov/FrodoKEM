import JointPick
import SignedView

/-! Standalone public selection game for FrodoPKE.
The challenger draws a shared ideal expansion and a list of ordinary key pairs.
The selector sees just the public keys and the encryption tag. It returns one
user or abstains. Only then is a fresh honest encryption seed sampled. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open ExtractableFrodoFailure
open Frodo.KEM (Profile)
open GHS25.Selector.Seed (IsSelection)
open Figure5MeasuredCCA (mean_switch)
open private QuantumFrodoFailure.mark from SecurityProofs.Quantum.FrodoFailure
open private Figure5QuantumCPA.mean_bind Figure5QuantumCPA.mean_pure
  from SecurityProofs.Quantum.Figure5.QuantumRecovery
open private SHAKEMatrix.flat_pair from SecurityProofs.Shared.SHAKEMatrix
open private rate_seed from WireUnion
open private coinIso from SignedView
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev Selection (p : Profile) (u : ℕ) :=
  (Seed p → Row p .enc) → (Fin u → Pub p) → PMF (Option (Fin u))

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]

private def report (w : Fin u → ℝ) (ok : IsSelection w) : PMF (Option (Fin u)) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (j.elim (1 - ∑ i, w i) w)) (by
    rw [Fintype.sum_option]
    change ENNReal.ofReal (1 - ∑ i, w i) + ∑ i, ENNReal.ofReal (w i) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ok.nonneg i),
        ← ENNReal.ofReal_add (sub_nonneg.mpr ok.total) (Finset.sum_nonneg (fun i _ => ok.nonneg i)),
        sub_add_cancel,ENNReal.ofReal_one])

private theorem report_mean (w : Fin u → ℝ) (ok : IsSelection w) (r : Fin u → ℝ) :
    mean (report w ok) (fun j => j.elim 0 r) = ∑ i, w i * r i := by
  rw [mean,Fintype.sum_option]
  simp only [Option.elim, mul_zero, zero_add, report, PMF.ofFintype_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_ofReal (ok.nonneg i)]

variable (base : Ietf.Primitives)

/-- The same challenge is valid for any chosen message under a fixed key. -/
def freshError (T : Figure5Expansion.Table p) (key : Material p) (m : Field p) : ℝ :=
  let pr := primitives p base T
  let ops := AlgebraicIetf.ops p pr
  let keys := Algebraic.pkeKeygen ops (ops.matrixSeed key.2) key.1
  mean (flat (Seed p)) fun r =>
    if (pke p pr).decrypt keys.2 ((pke p pr).encrypt keys.1 m r) ≠ m then 1 else 0

theorem freshError_eq_rate (T : Figure5Expansion.Table p) (key : Material p) (m : Field p) :
    freshError base T key m = rate p T key.1 := by
  unfold freshError
  dsimp only
  rw [rate_seed,Rewind.Public.uniform_mean]
  unfold DeferredSampling.mean
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply if_congr _ rfl rfl
  simp only [QuantumFrodoFailure.mark,decide_eq_true_eq]
  exact table_failure_iff p base T _ _ _ _

/-- The zero message suffices by freshError_eq_rate. No KEM simulation,
hidden bit, challenge tape or decryption oracle occurs in this game. -/
def selFail (s : Selection p u) : ℝ :=
  mean (tableLaw p) fun T => mean (flat (Fin u → Material p)) fun key =>
    mean (s (T .enc) (fun i => (plainKey base T (key i)).1)) fun j =>
      j.elim 0 (fun i => freshError base T (key i) (Vector.replicate p.secBytes 0))

private theorem reorder [Fintype (Setup p u)] (h : Setup p u → ℝ) :
    mean (law p u) h = mean (tableLaw p) fun T =>
      mean (flat (Fin u → Material p)) fun key =>
        mean (flat (Fin u → Field p)) fun fb =>
          mean (flat (G₁ p)) fun g => h ((coinIso p u) (key,fb),T,g) := by
  rw [mean_law,mean_switch,← flat_equiv (coinIso p u),← SHAKEMatrix.flat_pair]
  simp only [PMF.map, Function.comp_apply, Figure5QuantumCPA.mean_bind, Figure5QuantumCPA.mean_pure]

def Selection.choose (S : Selection p u) (E : Seed p → Row p .enc) (pk : Fin u → Pub p)
    (i : Fin u) : ℝ := (S E pk (some i)).toReal

private theorem selected_mean (S : Selection p u) (E : Seed p → Row p .enc)
    (pk : Fin u → Pub p) (r : Fin u → ℝ) :
    mean (S E pk) (fun j => j.elim 0 r) = ∑ i, S.choose E pk i * r i := by
  rw [mean,Fintype.sum_option]
  simp only [Option.elim,mul_zero,zero_add,Selection.choose]

theorem Selection.valid (S : Selection p u) (E : Seed p → Row p .enc) (pk : Fin u → Pub p) :
    IsSelection (S.choose E pk) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  have h := (mean_mono (S E pk)
    (f := fun j => j.elim (0:ℝ) (fun _ => 1)) (g := fun _ => 1)
    (by intro j _; cases j <;> simp)).trans_eq (const_mean (S E pk) 1)
  simpa only [selected_mean,mul_one] using h

theorem selFail_eq [Fintype (Setup p u)] (c : ℕ) (S : Selection p u) :
    selFail base S = mean (law p u) (fun θ => ∑ i,
      S.choose (θ.2.1 .enc) (cfg base c θ).pubs i * rate p θ.2.1 (θ.1 i).1) := by
  rw [reorder]
  unfold selFail
  simp only [selected_mean, freshError_eq_rate]
  apply congrArg (mean (tableLaw p))
  funext T
  apply congrArg (mean (flat (Fin u → Material p)))
  funext key
  let r := ∑ i, S.choose (T .enc) (fun j => (plainKey base T (key j)).1) i * rate p T (key i).1
  change r = mean (flat (Fin u → Field p)) (fun _ => mean (flat (G₁ p)) (fun _ => r))
  rw [const_mean,const_mean]

/-- Fill the unused key tag with zero bytes. -/
private def publicTable (E : Seed p → Row p .enc) : Figure5Expansion.Table p
  | .enc => E
  | .key => fun _ => Vector.replicate _ 0

variable [NeZero u] [LinearOrder (Derive p)]
    (A : Parallel.Strategy p W n u) (c D Q d : ℕ)
    (fit : ∀ keys, Parallel.Fits (A.play keys) D Q d)

def induced : Selection p u := fun E pk =>
  (flat (Fin u → Field p)).bind fun fb => (flat (G₁ p)).bind fun g =>
    report (pick base A c Q (publicTable E) pk g fb)
      (pick_valid base A c Q D d fit _ pk g fb)

/-- An equality on the full setup law, before any exceptional setups are charged. -/
theorem game_eq [Fintype (Setup p u)] :
    selFail base (induced base A c D Q d fit) = mean (law p u) (picked base A c Q) := by
  rw [reorder]
  unfold selFail induced
  simp only [Figure5QuantumCPA.mean_bind, report_mean, freshError_eq_rate]
  apply congrArg (mean (tableLaw p))
  funext T
  apply congrArg (mean (flat (Fin u → Material p)))
  funext key
  apply congrArg (mean (flat (Fin u → Field p)))
  funext fb
  apply congrArg (mean (flat (G₁ p)))
  funext g
  unfold picked
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x => x * rate p T (key i).1)
    (pick_enc_eq base A c Q (publicTable (T .enc)) T
      (fun j => (plainKey base T (key j)).1) g fb i rfl)

end
end Frodo.Security.SeedOnly.Wire
