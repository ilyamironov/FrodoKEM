import Selector.ClassicalFresh
import SecurityProofs.GHS.Swap

/-!
# Computational correctness from one public key

A randomized test sees one honest public key. It may decline. The score is
the joint probability of acceptance and a subsequent fresh failure, with
the worst message for this key. For Frodo every message has the same score.
The parameter u is the reciprocal of the allowed acceptance probability,
independent of the number of keys in the experiment (one).

The distinguishing gaps are absolute differences in acceptance probability.
The numerical certificate and the bounds on the running times of the tests
are supplied separately. This file treats independent words and matrices.
-/

open Frodo.Algebraic
open GHS25.Selector GHS25.Selector.Shift
open scoped Classical GHS25.Selector.Shift.Frodo
namespace Frodo.Security.GHSFrodo.PublicFailure
open UCCAAverage (expect)
open GHS.Extract (pub)
open GHS.Theorem8.Duplicate (bind_expect pure_expect)
open Shift.Frodo (Rule keyTapes encBlock decBlock)
open private ClassicalFresh.key_average ClassicalFresh.tape_average
  ClassicalFresh.mean_uniform from Selector.ClassicalFresh
open private GHS25.Selector.Shift.Frodo.uniform_array from Selector.TapeLaw
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {PK SK C M R : Type} [Fintype PK] [Fintype SK]

/-- The chance of choosing to try, before seeing encryption coins. -/
def attempts (P : STU.Base PK SK C M R) (f : PK → ℝ) : ℝ :=
  expect P.keygen (fun k => f k.1)

/-- A key-only filter gets the worst fresh message error on acceptance. -/
def joint [Fintype M] [Nonempty M] [Fintype R] [Nonempty R]
    (P : STU.Base PK SK C M R) (f : PK → ℝ) : ℝ :=
  expect P.keygen (fun k => f k.1 * GHS5.singleWorst P k)

/-- The assumption for a specified class of efficient public tests. -/
def secure [Fintype M] [Nonempty M] [Fintype R] [Nonempty R]
    (P : STU.Base PK SK C M R) (allowed : (PK → ℝ) → Prop) (u Δ : ℝ) : Prop :=
  ∀ f, allowed f → (∀ pk, 0 ≤ f pk ∧ f pk ≤ 1) →
    attempts P f ≤ 1/u → u * joint P f ≤ Δ

section Reduction
open Law
variable {X J A Y : Type} [Fintype X] [Fintype J] [Fintype A] [Fintype Y]
  [Nonempty A] [DecidableEq J] [AddCommGroup X] [AddCommGroup Y] {N : ℕ}
  {u e : ℝ} {χ : Law X} {h : (Fin N → X) → ℝ}
  (E : Experiment (Fin 1) (Fin 8) A (Fin N → X) Y)

omit [DecidableEq J] [Fintype J] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
private theorem mass_eq :
    E.χ.avg E.K = E.risk (fun _ _ => 1) := by
  have id := E.weighted_identity (fun _ => 1)
  simp only [mul_one, avg_const] at id
  rw [Experiment.risk]
  simp only [Fin.sum_univ_one, mul_one]
  simpa only [avg, uniform, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one,
    div_one, one_mul] using id

private theorem sparse (F : Estimate J χ u h) (hu : 0 < u)
    (mass : E.χ.avg E.K ≤ 1/u)
    (law : E.χ = χ.iid (Fin N)) (add : ∀ a x d, E.φ a (x+d) = E.φ a x + E.φ a d)
    (plain : E.gap E.test ≤ e)
    (shifted : ∀ j ∈ F.active, E.gap (E.shiftedTest ((F.shifts j).iid (Fin N))) ≤ e)
    (p : Tapes (Fin 1) X N → Fin 1 → ℝ) (hp : ∀ t i, p t i ≤ 8 * ∑ c, h (t (i,c))) :
    u * E.risk p ≤ (1 + 2*u*e) * F.delta := by
  have agg := Frequency.aggregate (ρ := fun j => conv χ.mass (F.shifts j).mass)
    F.active χ.nonneg F.cpos F.mpos (fun x => (E.K_bounds x).1) (fun x => (E.K_bounds x).2)
    F.env hu ((abs_nonneg _).trans plain) F.order (fun j _ => conv_nonneg χ (F.shifts j))
    (fun j hj => conv_pos χ (F.shifts j) (F.positive j hj)) F.Upos F.npos
    (fun j hj => E.shifted_iid_le_of_mass χ (F.shifts j) law mass add plain (shifted j hj))
    F.moment F.root
  have r := E.risk_le χ law h p hp
  rw [Fintype.card_fin, Nat.cast_one, one_mul] at r
  refine (mul_le_mul_of_nonneg_left r hu.le).trans ?_
  rw [mul_left_comm u, Estimate.delta, mul_left_comm (1 + 2*u*e)]
  exact mul_le_mul_of_nonneg_left agg (by norm_num)
end Reduction

section Frodo
variable {d n bits grid : ℕ} {W : Type} [Fintype W] [Nonempty W]
  {χ : Law (Residue d)} {u e : ℝ}

def single (f : PKE.Design d n → ℝ) (ok : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    Rule (Fin 1) d n :=
  ClassicalFresh.rule (fun pk _ => f (pk 0)) (fun pk _ => (ok _).1)
    (fun pk => by rw [Fin.sum_univ_one]; exact (ok _).2)

private theorem only_one (gen : ProbComp (PK × SK)) (f : PK × SK → ℝ) :
    expect (STEventTrace.keys gen 1) (fun v => f (v 0)) = expect gen f := by
  simp only [STEventTrace.keys, bind_expect, pure_expect]
  rfl

/-- The column test has exactly the public filter's attempt probability
under an honest LWE column. -/
private theorem attempts_eq (sample : W → Residue d) (bits : ℕ)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (f : PKE.Design d n → ℝ) (ok : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    let E := (single f ok).experiment χ
    attempts P f = E.χ.avg E.K := by
  dsimp only
  rw [mass_eq, attempts, ← only_one, ClassicalFresh.key_average, Experiment.risk,
      GHS25.Selector.Shift.Frodo.uniform_array, ← ClassicalFresh.mean_uniform]
  apply congrArg DeferredSampling.mean
  funext A
  let E := (single f ok).experiment χ
  refine Eq.trans ?_ (ClassicalFresh.tape_average (u := 1) (n := n) sample word symm
    (fun t => ∑ i, E.choose A (E.columns A t) i * 1))
  apply congrArg DeferredSampling.mean
  funext v
  rw [Fin.sum_univ_one, mul_one]
  apply congrArg f
  apply Prod.ext
  · rfl
  · funext c
    exact (Shift.Frodo.signed_response (n:=n) (A 0)
      (sample ∘ ((v 0).1 c).1) (sample ∘ ((v 0).1 c).2)).symm

private theorem joint_eq (sample : W → Residue d) (hbd : bits ≤ d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (f : PKE.Design d n → ℝ) (ok : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    joint P f = ((single f ok).experiment χ).risk (Shift.Frodo.p χ bits) := by
  have h := ClassicalFresh.risk_eq (u := 1) sample hbd word symm
    (fun pk _ => f (pk 0)) (fun pk _ => (ok _).1)
    (fun pk => by rw [Fin.sum_univ_one]; exact (ok _).2)
  simp only [Fin.sum_univ_one] at h
  dsimp only
  rw [joint, ← only_one]
  exact h

/-- A one-public-key test, restricted to an arbitrary fraction 1/u of
honest public keys. The LWE gaps refer to one ordinary column. -/
theorem frodo_public_failure (sample : W → Residue d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (F : Shift.Frodo.Certificate χ u bits grid) (hu : 0 < u)
    (f : PKE.Design d n → ℝ) (ok : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (mass : attempts (scheme n sample (encBlock d bits) (decBlock d bits)) f ≤ 1/u)
    (plain : Shift.Frodo.columnGap χ ((single f ok).experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, Shift.Frodo.columnGap χ
      (((single f ok).experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    u * joint P f ≤ (1 + 2*u*e) * (F.estimate n).delta := by
  dsimp only
  rw [joint_eq sample F.width.le word F.symm f ok]
  rw [attempts_eq sample bits word F.symm f ok] at mass
  let E := (single f ok).experiment χ
  refine sparse E (F.estimate n) hu mass rfl Shift.Frodo.response_add ?_ ?_ _
    (Shift.Frodo.p_row χ bits)
  · rw [Shift.Frodo.gap_eq_columnGap E χ F.symm rfl rfl]
    exact plain
  · intro j hj
    rw [Shift.Frodo.gap_eq_columnGap E χ F.symm rfl rfl]
    exact shifted j hj
end Frodo
end
end Frodo.Security.GHSFrodo.PublicFailure

noncomputable section
namespace Frodo.Security.GHSFrodo.PublicFailure
open GHS25.Selector.Shift
open GHS25.Selector.Shift.Law

variable {X PK : Type*} [Fintype X] {u : ℕ} [NeZero u]
    (χ : Law X) (pk : X → PK) (f : (Fin u → PK) → Fin u → ℝ)

/-- Embed the one public key in a uniform slot. Try only if the
multi-user procedure selects that slot. No secret of the target is used. -/
def slotFilter (y : PK) : ℝ :=
  (uniform (Fin u)).avg fun i => (χ.iid (Fin u)).avg fun t =>
    f (Function.update (pk ∘ t) i y) i

theorem slotFilter_bounds
    (nonneg : ∀ v i, 0 ≤ f v i) (total : ∀ v, ∑ i, f v i ≤ 1) (y : PK) :
    0 ≤ slotFilter χ pk f y ∧ slotFilter χ pk f y ≤ 1 := by
  refine avg_bounds _ (fun i => avg_bounds _ (fun t => ?_))
  let v := Function.update (pk ∘ t) i y
  exact ⟨nonneg v i, (Finset.single_le_sum (fun j _ => nonneg v j)
    (Finset.mem_univ i)).trans (total v)⟩

/-- The probability of trying and failing on a single key, multiplied
by the user count, is exactly the selected risk. The identity works
for any score on the full key-generation tape. -/
theorem slotFilter_identity (loss : X → ℝ) :
    (u : ℝ) * χ.avg (fun x => slotFilter χ pk f (pk x) * loss x) =
      (χ.iid (Fin u)).avg (fun t => ∑ i, f (pk ∘ t) i * loss (t i)) := by
  unfold slotFilter
  simp only [avg_mul]
  rw [avg_comm χ (uniform (Fin u)), avg_sum]
  conv_rhs => rw [sum_as_avg]
  rw [Fintype.card_fin]
  apply congrArg (fun z : ℝ => (u : ℝ) * z)
  apply congrArg (avg (uniform (Fin u)))
  funext i
  rw [← resample χ i]
  apply congrArg (avg χ)
  funext x
  apply congrArg (avg (χ.iid (Fin u)))
  funext t
  have h : pk ∘ Function.update t i x = Function.update (pk ∘ t) i (pk x) := by
    funext j
    by_cases e : j = i
    · subst j
      simp
    · simp [Function.update_of_ne e]
  rw [h, Function.update_self]

theorem slotFilter_mass (total : ∀ v, ∑ i, f v i ≤ 1) :
    χ.avg (fun x => slotFilter χ pk f (pk x)) ≤ 1 / (u : ℝ) := by
  have h := slotFilter_identity χ pk f (fun _ => 1)
  simp only [mul_one] at h
  rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u) : (0 : ℝ) < u), mul_comm, h]
  exact ((χ.iid (Fin u)).avg_mono (g := fun _ => 1) (fun t => total (pk ∘ t))).trans_eq
    (avg_const _ _)

end Frodo.Security.GHSFrodo.PublicFailure
end

namespace Frodo.Security.GHSFrodo.PublicFailure
open OracleComp UCCAAverage GHS.Extract
open Shift.Frodo (encBlock decBlock)
open private GHS.Theorem7.Swap.product_law from SecurityProofs.GHS.Swap
noncomputable section
variable {PK SK C M R : Type} [Fintype PK] [Fintype SK] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] {u : ℕ} [NeZero u]
  (P : STU.Base PK SK C M R)

def keyDistribution (ok : probFailure P.keygen = 0) : Law (PK × SK) where
  mass k := (probOutput P.keygen k).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by simpa only [expect, mul_one] using expect_const P.keygen ok 1

/-- The resource class must cover the simulated public selection program
and generating the other keys. This is the exact score used for the
independent-key GHS25 reduction. -/
theorem selected_of_secure (ok : probFailure P.keygen = 0)
    (f : (Fin u → PK) → Fin u → ℝ)
    (nonneg : ∀ v i, 0 ≤ f v i) (total : ∀ v, ∑ i, f v i ≤ 1)
    {allowed : (PK → ℝ) → Prop} {Δ : ℝ}
    (profile : secure P allowed u Δ)
    (budget : allowed (slotFilter (keyDistribution P ok) Prod.fst f)) :
    expect (STEventTrace.keys P.keygen u)
      (fun ks => ∑ i, f (pub ks) i * GHS5.singleWorst P (ks i)) ≤ Δ := by
  let χ := keyDistribution P ok
  rw [GHS.Theorem7.Swap.product_law]
  refine (slotFilter_identity χ Prod.fst f (GHS5.singleWorst P)).symm.trans_le ?_
  exact profile _ budget (slotFilter_bounds χ Prod.fst f nonneg total) (slotFilter_mass χ Prod.fst f total)

/-- One DLWE bound valid for all induced tests establishes the PKE assumption.
No key shifts or column indices occur in the assumption itself. -/
theorem frodo_secure {d n bits grid : ℕ} {W : Type} [Fintype W] [Nonempty W]
    {χ : Law (Residue d)} {scale e : ℝ} (sample : W → Residue d)
    (word : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (F : Shift.Frodo.Certificate χ scale bits grid) (hu : 0 < scale)
    (allowed : (PKE.Design d n → ℝ) → Prop)
    (lwe : ∀ f, allowed f → ∀ ok : ∀ y, 0 ≤ f y ∧ f y ≤ 1,
      let E := (single f ok).experiment χ
      Shift.Frodo.columnGap χ E.test ≤ e ∧
      ∀ j ∈ F.active, Shift.Frodo.columnGap χ
        (E.shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    secure (scheme n sample (encBlock d bits) (decBlock d bits)) allowed scale
      ((1 + 2*scale*e) * (F.estimate n).delta) := by
  intro f hf ok mass
  exact frodo_public_failure sample word F hu f ok mass (lwe f hf ok).1 (lwe f hf ok).2

end
end Frodo.Security.GHSFrodo.PublicFailure

namespace Frodo.Security.GHSFrodo.PublicFailure
open UCCAAverage (expect)
open DeferredSampling (mean)
open Shift.Frodo (Block keyTapes encTapes encLast raw_recover recover encode decode fails_iff
  codec encBlock decBlock)
open private ClassicalFresh.key_average from Selector.ClassicalFresh
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000
variable {d n bits : ℕ} {W : Type} [Fintype W] [Nonempty W]

/-- On every honest Frodo key, each message has the worst-message rate.
The equality inside the mean holds pointwise in the encryption coins. -/
theorem frodo_message (sample : W → Residue d) (hbd : bits ≤ d)
    (A : Mat d n n) (v : Cell W n) (m : Shift.Frodo.Block (ZMod (2^bits))) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    let k := keyPair sample A v.1
    GHS5.singleWorst P k =
      mean (fun r => if P.dec k.2 (P.enc k.1 m r) = some m then 0 else 1) := by
  let T : Table W Unit (Coins W n) n := Sum.elim (fun _ => v) (fun r => (v.1, r))
  let P := scheme n sample (encBlock d bits) (decBlock d bits)
  let k := keyPair sample A v.1
  refine Eq.trans (Shift.Frodo.singleWorst_eq sample hbd T A v) ?_
  apply congrArg (mean (X := Coins W n))
  funext r
  let w : Cell W n := (v.1,r)
  have hreal : P.dec k.2 (P.enc k.1 m r) = some
      (recover (encode d bits) (decode d bits) A (keyTapes sample v) m
        (encTapes sample w) (encLast sample w)) :=
    congrArg some (raw_recover sample bits A v w m)
  have hh := fails_iff (codec hbd) A (keyTapes sample v) m
    (encTapes sample w) (encLast sample w)
  change Shift.Frodo.failure sample bits v w = if P.dec k.2 (P.enc k.1 m r) = some m then 0 else 1
  unfold Shift.Frodo.failure Shift.Frodo.ind
  rw [← hh]
  split
  · rename_i bad
    exact (ite_eq_right (fun ok => bad (Option.some.inj (hreal.symm.trans ok)))).symm
  · rename_i ok
    exact (ite_eq_left (hreal.trans (congrArg some (not_not.mp ok)))).symm

/-- Thus one may use the adversary's public message, including a fixed zero
message, in place of the worst-message score. -/
theorem joint_message (sample : W → Residue d) (hbd : bits ≤ d)
    (f : PKE.Design d n → ℝ) (m : PKE.Design d n → Shift.Frodo.Block (ZMod (2^bits))) :
    let P := scheme n sample (encBlock d bits) (decBlock d bits)
    joint P f = expect P.keygen (fun k => f k.1 *
      mean (fun r => if P.dec k.2 (P.enc k.1 (m k.1) r) = some (m k.1) then 0 else 1)) := by
  dsimp only
  rw [joint]
  conv_lhs => rw [← only_one, ClassicalFresh.key_average]
  conv_rhs => rw [← only_one, ClassicalFresh.key_average]
  apply congrArg mean
  funext A
  apply congrArg mean
  funext v
  exact congrArg (fun z => f (keyPair sample (A 0) (v 0).1).1 * z)
    (frodo_message sample hbd (A 0) (v 0) _)

end
end Frodo.Security.GHSFrodo.PublicFailure
