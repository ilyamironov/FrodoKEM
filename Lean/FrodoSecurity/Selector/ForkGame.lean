import Selector.ForkSearch
import Selector.ForkOutput
import SecurityProofs.Quantum.GHS5.Theorem5
import SecurityProofs.Quantum.GHS5.ValidPlan

/-!
# Selection in the actual Theorem 5 game

The algorithm used for public selection takes the encryption map, public
keys, messages, hash table, salts and challenge coins. It is independent of
the secret keys. The secret-dependent score is used only in the analysis.
-/
namespace Frodo.Security.GHS5
open QuantumDecapInstrument QuantumExtract QuantumPuncture QuantumDecapInstrument.Sequence
open Figure5MixtureSecurity SHAKEMatrix
open GHS25.Selector
open scoped Classical
open private owner badCoins badCoins_le from SecurityProofs.Quantum.GHS5.Rate

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 5500

variable {PK SK M R C S K Z : Type} {u c : ℕ}
  [Fintype R] [Nonempty R] [Fintype M] [Nonempty M] [Fintype PK]
  [Fintype S] [Fintype Z] [LinearOrder (PK × M × S)]
  [Fintype SK] [Fintype C] [Fintype K] [Nonempty S] [Nonempty K]

namespace Plan

/-- Erasing the private checks from the compiled execution is exact. -/
theorem selectorTrace_eq (P : STU.Base PK SK C M R) (pk : Fin u → PK) (sk : Fin u → SK)
    (z : R) (salt : Slot u c → S) (w : Tape u c PK M C S K) (b : Bool)
    (a : Plan u c PK M R C S K Z) (l : History u C S) (F : Finset (PK × M × S))
    (v : Ket (PK × M × S) R Z) :
    (a.compile P pk sk z salt w b true l).publicTrace F v =
      a.selectorTrace P.enc pk z salt w b l F v := by
  have de : (fun a b : PK × M × S => LinearOrder.toDecidableEq a b) =
       (inferInstance : DecidableEq (PK × M × S)) := Subsingleton.elim _ _
  induction a generalizing l F v with
  | done => rfl
  | gate _ _ ih | readH _ _ ih | observe _ _ ih =>
    simp only [compile, Tree.publicTrace, selectorTrace, ih]
  | readG _ _ ih | challenge _ _ ih =>
    simp only [compile, Tree.publicTrace, selectorTrace, ih]
    rw [de]
  | decap i ct s t ih =>
    by_cases h : forbidden true pk l i ct s <;>
      simp only [compile, selectorTrace, h, ite_true, ite_false, Tree.publicTrace, ih, request]

end Plan

/-- The selector reports at most one user. Absent queries and unregistered
addresses contribute no mass. No injectivity or spread assumption is needed.
A trivial decryption algorithm suffices to apply the trace semantics. -/
theorem output_subprobability (enc : PK → M → R → C) (pk : Fin u → PK) (z : R)
    (A : Adversary u c PK M R C S K Z) (g h d : ℕ) (cap : A.Bounded g h d)
    (w : Tape u c PK M C S K) (salt : Slot u c → S) (b : Bool) :
    ∑ i, output enc pk z A g w salt b i ≤ 1 := by
  by_cases hu : u = 0
  · subst u
    simp
  let P : STU.Base PK Unit C M R := ⟨pure (pk ⟨0,Nat.pos_of_ne_zero hu⟩,()), enc, fun _ _ => none⟩
  let sk := fun _ : Fin u => ()
  let bound (a : Finset R) : (a.card : ℝ) / Fintype.card R ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < Fintype.card R)).mpr
      (Nat.cast_le.mpr (Finset.card_le_univ a))
  have cert := Plan.valid P pk sk z salt w b (A.screen.plan pk) g h d (A.screen_bounded cap pk)
    (ε := 1) (fun _ _ _ => bound _)
  let v := uniformTable (X := PK × M × S) (Y := R) (A.screen.initial pk)
  have run := Tree.selector_run (failureSet P pk sk) (fun _ => 1) 1 zero_le_one
    (fun _ => bound _) (peak salt) _ ∅ _ g d cert v v (by intro x mem; simp at mem)
  have unit := Tree.selector_clean (failureSet P pk sk)
    ((A.screen.plan pk).compile P pk sk z salt w b true []) (A.screen.initial pk) (A.screen.unit pk)
  have mass := run.user_subprobability unit.2.2 (publicOwner pk)
  rw [Plan.selectorTrace_eq] at mass
  exact mass

private theorem owner_bound (P : STU.Base PK SK C M R) (ks : Keys u PK SK)
    (inj : Function.Injective (pub ks)) (x : PK × M × S) :
    ((failureSet P (pub ks) (sec ks) x).card : ℝ) / Fintype.card R ≤
      Search.rate (publicOwner (pub ks)) (fun i => singleWorst P (ks i)) x := by
  rw [Search.rate, publicOwner]
  split
  · rename_i addressed
    let i := addressed.choose
    have hi : pub ks i = x.1 := addressed.choose_spec
    have sub : failureSet P (pub ks) (sec ks) x ⊆ badCoins P (ks i) x.2.1 := by
      intro y mem
      obtain ⟨j,hj,bad⟩ := owner P ks x mem
      rwa [show i = j from inj (hi.trans hj.symm)]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
      (by positivity)).trans (badCoins_le P (ks i) x.2.1)
  · rename_i absent
    have empty : failureSet P (pub ks) (sec ks) x = ∅ := by
      ext y
      simp
      intro mem
      obtain ⟨i,hi,_⟩ := owner P ks x mem
      exact absent ⟨i,hi⟩
    simp [empty]

theorem selection_trial (P : STU.Base PK SK C M R) (ks : Keys u PK SK) (z : R)
    (A : Adversary u c PK M R C S K Z) (g h d : ℕ) (cap : A.Bounded g h d)
    (ε : ℝ) (lo : 0 ≤ ε) (spread : ∀ i, Spread P (pub ks i) ε)
    (w : Tape u c PK M C S K) (salt : Slot u c → S) (b : Bool) :
    auditTrial P ks z A.screen w salt b ≤
      failurePrice g d (selectedTrial P ks z A g w salt b) ε (peak salt) := by
  unfold auditTrial
  rw [FFP.solver_eq]
  by_cases inj : Function.Injective (pub ks)
  · have cert := Plan.valid P (pub ks) (sec ks) z salt w b (A.screen.plan (pub ks))
      g h d (A.screen_bounded cap _) spread
    have bound := Tree.selector_uniform (failureSet P (pub ks) (sec ks))
      (Search.rate (publicOwner (pub ks)) (fun i => singleWorst P (ks i)))
      ε lo (owner_bound P ks inj) (peak salt) _ g d cert (A.screen.initial (pub ks)) (A.screen.unit (pub ks))
    rw [Plan.selectorTrace_eq, Search.score_owner, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at bound
    apply bound.trans_eq
    unfold failurePrice selectedTrial output
    rw [Real.sqrt_mul' _ lo]
    ring
  · simp only [Adversary.screen, ite_eq_right inj, Plan.compile, Tree.ffp]
    exact sq_nonneg _

/-- Joint concavity in the weighted error and occupancy. In particular a
selector may adapt to the observed salts. -/
theorem selection_price_mean {I : Type} [Fintype I] (μ : PMF I) (g d : ℕ) (ε : ℝ)
    (lo : 0 ≤ ε) (y T : I → ℝ) (hy : ∀ i, 0 ≤ y i) (hT : ∀ i, 0 ≤ T i)
    {δ τ : ℝ} (avg : mean μ y ≤ δ) (occ : mean μ T ≤ τ) :
    mean μ (fun i => failurePrice g d (y i) ε (T i)) ≤ failurePrice g d δ ε τ := by
  let A := g * (2 * √2)
  let B := d * (2 * √ε)
  have eq (r t : ℝ) : failurePrice g d r ε t = (A * √r + B * (1 + √t))^2 := by
    unfold failurePrice A B
    rw [Real.sqrt_mul' _ lo]
    ring
  have total : ∑ i, (μ i).toReal = 1 := by simpa [mean] using const_mean μ 1
  simp only [eq]
  apply Search.weighted_mean (fun i => (μ i).toReal) y T (fun i => A * √(y i) + B * (1 + √(T i)))
    (fun _ => ENNReal.toReal_nonneg) total hy hT _ avg occ (by unfold A; positivity)
    (by unfold B; positivity) (fun _ => le_rfl)
  intro i
  unfold A B
  positivity

private theorem half_bits (f : Bool → ℝ) :
    mean (SHAKEMatrix.flat Bool) f = (1/2:ℝ) * (f true + f false) := by
  simp only [mean,Fintype.sum_bool,SHAKEMatrix.flat,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
    Fintype.card_bool,Nat.cast_ofNat]
  norm_num
  ring

/-- Solve the actual failure game by selecting a single public query. -/
theorem failure_selection (P : STU.Base PK SK C M R) (keys : PMF (Keys u PK SK)) (z : R)
    (A : Adversary u c PK M R C S K Z) (g h d : ℕ) (cap : A.Bounded g h d)
    (δ ε : ℝ) (avg : mean keys (selectedRate P z A g) ≤ δ)
    (lo : 0 ≤ ε) (spread : SpreadOn P keys ε) :
    findFailure P keys z A.screen ≤ failurePrice g d δ ε (tau u c S) := by
  let audit := fun ks w salt => auditTrial P ks z A.screen w salt
  let θ := tau u c S
  have nn : 0 ≤ θ := by unfold θ tau; positivity
  have all : findFailure P keys z A.screen = mean keys fun ks =>
      mean (SHAKEMatrix.flat (Tape u c PK M C S K)) fun w => mean (SHAKEMatrix.flat (Slot u c → S)) fun salt =>
        mean (SHAKEMatrix.flat Bool) (audit ks w salt) := by
    simp only [findFailure,expectation,audit,half_bits,mean_scale]
    ring
  rw [all]
  refine le_trans ?_ (selection_price_mean keys g d ε lo (selectedRate P z A g)
    (fun _ => θ) (selectedRate_nonneg P z A g) (fun _ => nn) avg (const_mean keys θ).le)
  apply mean_mono
  intro ks pos
  let rate := selectedTrial P ks z A g
  have hn : ∀ w s b, 0 ≤ rate w s b := selectedTrial_nonneg P ks z A g
  let tape := SHAKEMatrix.flat (Tape u c PK M C S K)
  let salts := SHAKEMatrix.flat (Slot u c → S)
  let bits := SHAKEMatrix.flat Bool
  let yt := fun w => mean salts (fun s => mean bits (rate w s))
  have ht : ∀ w, 0 ≤ yt w := fun w => selection_mean_nn _ fun s => selection_mean_nn _ (hn w s)
  refine le_trans ?_ (selection_price_mean tape g d ε lo yt (fun _ => θ) ht
    (fun _ => nn) le_rfl (const_mean tape θ).le)
  apply mean_mono
  intro w _
  refine le_trans ?_ (selection_price_mean salts g d ε lo
    (fun s => mean bits (rate w s)) (fun s => peak s) (fun s => selection_mean_nn _ (hn w s))
    (fun _ => by positivity) le_rfl mean_peak)
  apply mean_mono
  intro salt _
  refine le_trans ?_ (selection_price_mean bits g d ε lo (rate w salt) (fun _ => peak salt)
    (hn w salt) (fun _ => by positivity) le_rfl (const_mean bits _).le)
  exact mean_mono _ fun b _ => selection_trial P ks z A g h d cap ε lo (spread ks pos) w salt b

/-- The per-user explicit-rejection theorem with the public selector
score as its only correctness premise. The collision fee is unchanged. -/
theorem theorem5_selection_user (P : STU.Base PK SK C M R) (keys : PMF (Keys u PK SK)) (z : R)
    (A : Adversary u c PK M R C S K Z) (g h d : ℕ) (cap : A.Bounded g h d)
    (δ ε : ℝ) (avg : mean keys (selectedRate P z A g) ≤ δ)
    (lo : 0 ≤ ε) (hi : ε ≤ 1) (spread : SpreadOn P keys ε) :
    cca P keys z A false ≤ cpa P.enc keys z A.screen.toCPA +
      failurePrice g d δ ε (tau u c S) + jointPrice ε g d (tau u c S) + collision keys / 2 :=
  (joint_bound_user P keys z A g h d cap ε lo hi spread).trans
    (add_le_add (add_le_add (add_le_add le_rfl
      (failure_selection P keys z A g h d cap δ ε avg lo spread)) le_rfl) le_rfl)

end
end Frodo.Security.GHS5
