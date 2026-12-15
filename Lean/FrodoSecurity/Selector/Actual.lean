import Selector.SeedPrefix
import Selector.ForkOutput
import SecurityProofs.GHSFrodo.SeedSetup
import SecurityProofs.Quantum.Figure5.QuantumRecovery

/-!
# From the seeded GHS5 game to the public selection law

Reindex the uniform tagged expansion table as two independent tables and
separate the key labels from the public matrices. The reindexing includes
all repeated key labels. It does not resample any encryption entries.
-/

namespace GHS25.Selector.SeedPrefix

open scoped Classical
open Frodo.Security Frodo.Algebraic PKE GHSFrodo
open Figure5MixtureSecurity (mean)
open Seed Finset
open Shift.Law (uniform)
open private separate_seeds from SecurityProofs.GHSFrodo.SeedSetup
open private Figure5QuantumCPA.mean_bind Figure5QuantumCPA.mean_pure
  from SecurityProofs.Quantum.Figure5.QuantumRecovery
noncomputable section

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 230000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false

private theorem unif_E {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    E (uniform X) f = DeferredSampling.mean f := by
  simp only [E, Shift.Law.uniform, ← mul_sum, DeferredSampling.mean, div_eq_inv_mul, mul_one]

private theorem iid_E {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty Y] (f : (X → Y) → ℝ) :
    E ((uniform Y).iid X) f = DeferredSampling.mean f := by
  rw [← unif_E]
  simp only [E, Shift.Law.iid, Shift.Law.uniform, prod_const, card_univ, Fintype.card_fun,
    Nat.cast_pow, one_div_pow]

private theorem avg_E {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Seed.Law X) (f : X → Y → ℝ) :
    DeferredSampling.mean (fun y => E μ fun x => f x y) =
      E μ (fun x => DeferredSampling.mean (f x)) := by
  simp only [← unif_E]
  exact (E_swap μ (uniform Y) f).symm

private theorem mean_select {J X : Type} [Fintype J] [Fintype X]
    (μ : PMF X) (f : X → J → ℝ) (r : J → ℝ) :
    mean μ (fun x => ∑ i, f x i * r i) = ∑ i, mean μ (fun x => f x i) * r i := by
  simp only [mean, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

private theorem split_mean {I R V : Type} [Fintype I] [Fintype R] [Fintype V]
    (f : (I ⊕ R → V) → ℝ) :
    DeferredSampling.mean f =
      DeferredSampling.mean (fun T : I → V => DeferredSampling.mean fun D : R → V =>
        f (Sum.elim T D)) := by
  rw [← DeferredSampling.mean_reindex (Equiv.sumArrowEquivProdArrow I R V).symm,
    DeferredSampling.mean_prod]
  rfl

variable {Ω U I R V H : Type} [Fintype Ω] [Fintype U] [Fintype I] [Nonempty I]
    [Fintype R] [Nonempty R] [Fintype V] [Fintype H] [Nonempty V]
    {qXOF : ℕ} {B δ₁ : ℝ}

/-- The real score given a complete table and a list of possibly repeated labels. -/
def givenLabels (M : Model Ω U I R V H qXOF B δ₁) (T : I ⊕ R → V)
    (k : U → I) : ℝ :=
  E M.μ (fun w => select
    (choose M w (fun i => T (.inl (k i))) (fun x => T (.inl x)) (fun r => T (.inr r)))
    (fun i => empirical fun r => M.failure (T (.inl (k i))) (T (.inr r))))

theorem labels_mean (M : Model Ω U I R V H qXOF B δ₁) :
    DeferredSampling.mean (fun T => DeferredSampling.mean (givenLabels M T)) =
      actualRate M := by
  unfold givenLabels
  rw [DeferredSampling.mean_comm]
  simp only [actualRate, labels, iid_E, unif_E]
  apply congrArg DeferredSampling.mean
  funext k
  rw [split_mean]
  apply congrArg DeferredSampling.mean
  funext T
  exact avg_E M.μ (fun w D => select (choose M w (T ∘ k) T D)
    (fun i => empirical (fun r => M.failure (T (k i)) (D r))))

variable {d n u c : ℕ} {W Msg S K Z : Type}
    [Fintype W] [Nonempty W] [Fintype Msg] [Nonempty Msg] [Fintype S] [Nonempty S]
    [Fintype K] [Nonempty K] [Fintype Z] [Nonempty Z] [LinearOrder (Design d n × Msg × S)]

private theorem short_mean (sample : W → Residue d) (T : Table W I R n)
    (f : (Fin u → Design d n × Mat d n 8) → ℝ) :
    mean (shortKeys sample T u) f = DeferredSampling.mean (fun k : Fin u → I =>
      mean (Hybrid.inds u fun _ => drawA d n) fun a =>
        f (fun i => keyPair sample (a i) (T (.inl (k i))).1)) := by
  rw [separate_seeds]
  simp only [PMF.map]
  rw [PMF.bind_comm (Hybrid.inds u (fun _ => drawA d n)) (PMF.uniformOfFintype (Fin u → I))]
  rw [Figure5QuantumCPA.mean_bind]
  simp only [Figure5QuantumCPA.mean_bind, Function.comp_apply, Figure5QuantumCPA.mean_pure]
  simp only [mean, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_sum, DeferredSampling.mean, div_eq_inv_mul]

open GHS5 SHAKEMatrix

private def public_average {PK C : Type} [Fintype PK] [Fintype C]
    (enc : PK → Msg → R → C) (pk : Fin u → PK)
    (A : GHS5.Adversary u c PK Msg R C S K Z) (z : R) (g : ℕ) (i : Fin u)
    [LinearOrder (PK × Msg × S)] : ℝ :=
  mean (flat (GHS5.Tape u c PK Msg C S K)) fun w =>
    mean (flat (GHS5.Slot u c → S)) fun salt =>
      mean (flat Bool) fun b => GHS5.output enc pk z A g w salt b i

/-- The probability that a measured public read reports user i. The table
and label list are fixed. Average the public matrices and simulation tapes,
with no multiplication by secret failure probabilities. -/
def publicOutput (sample : W → Residue d) (encode : Msg → Mat d 8 8)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) Msg R (Body d n) S K Z)
    (z : R) (g : ℕ) (T : Table W I R n) (k : Fin u → I) (i : Fin u) : ℝ :=
  mean (Hybrid.inds u fun _ => drawA d n) fun a =>
    public_average (shortEnc sample encode T)
      (fun j => (keyPair sample (a j) (T (.inl (k j))).1).1) (A T) z g i

/-- Two local implementation obligations. The first only compares outcome
probabilities at every fixed table, label list, and output user. The second
compares the risk for one key to the empirical risk in its encryption
subtable. Neither obligation assumes a bound on a selected error. -/
structure Actual (M : Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (sample : W → Residue d) (encode : Msg → Mat d 8 8) (decode : Mat d 8 8 → Msg)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) Msg R (Body d n) S K Z)
    (z : R) (g : ℕ) : Prop where
  output_eq : ∀ (T : Table W I R n) (k : Fin u → I) (i : Fin u),
    E M.μ (fun w => choose M w (fun j => T (.inl (k j)))
      (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
    publicOutput sample encode A z g T k i
  failure_eq : ∀ (T : Table W I R n) (a : Mat d n n) (v : Cell W n),
    singleWorst (shortScheme sample encode decode T) (keyPair sample a v.1) =
      empirical (fun r => M.failure v (T (.inr r)))

variable {M : Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁}
    {sample : W → Residue d} {encode : Msg → Mat d 8 8} {decode : Mat d 8 8 → Msg}
    {A : Table W I R n → GHS5.Adversary u c (Design d n) Msg R (Body d n) S K Z}
    {z : R} {g : ℕ}

private theorem average_report {A₀ B₀ C₀ D₀ J : Type}
    [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀] [Fintype J]
    (p : PMF A₀) (q : PMF B₀) (r : PMF C₀) (s : PMF D₀)
    (ν : Seed.Law Ω) (risk : J → ℝ) (out : Ω → J → ℝ)
    (trial : A₀ → B₀ → C₀ → D₀ → ℝ) (report : A₀ → B₀ → C₀ → D₀ → J → ℝ)
    (ht : ∀ a b c d, trial a b c d = ∑ j, report a b c d j * risk j)
    (ho : ∀ j, E ν (fun w => out w j) = mean p (fun a => mean q (fun b =>
        mean r (fun c => mean s (fun d => report a b c d j))))) :
    mean p (fun a => mean q (fun b => mean r (fun c => mean s (trial a b c)))) =
    E ν (fun w => select (out w) risk) := by
  simp only [show ∀ a b c, trial a b c =
      fun d => ∑ j, report a b c d j * risk j from fun a b c => funext (ht a b c),
    mean_select, select, E_sum, E_mul, ho]

private theorem average_game {PK SK C X : Type} [Fintype PK] [Fintype C] [Fintype X]
    [LinearOrder (PK × Msg × S)]
    (P : STU.Base PK SK C Msg R) (adv : GHS5.Adversary u c PK Msg R C S K Z)
    (r : Fin u → ℝ) (p : PMF X) (keys : X → GHS5.Keys u PK SK)
    (ν : Seed.Law Ω) (out : Ω → Fin u → ℝ)
    (single : ∀ a i, singleWorst P (keys a i) = r i)
    (ho : ∀ i, E ν (fun w => out w i) =
      mean p (fun a => public_average P.enc (pub (keys a)) adv z g i)) :
    mean p (fun a => selectedRate P z adv g (keys a)) =
      E ν (fun w => select (out w) r) := by
  let report := fun a => GHS5.output P.enc (pub (keys a)) z adv g
  have trial (a : X) (w : GHS5.Tape u c PK Msg C S K)
      (s : GHS5.Slot u c → S) (b : Bool) :
      selectedTrial P (keys a) z adv g w s b =
        ∑ i, report a w s b i * r i :=
    sum_congr rfl fun i _ => congrArg (report a w s b i * ·) (single a i)
  exact average_report p (flat (GHS5.Tape u c PK Msg C S K))
    (flat (GHS5.Slot u c → S)) (flat Bool) ν r out
    (fun a => selectedTrial P (keys a) z adv g) report trial ho

private theorem Actual.for_table (h : Actual M sample encode decode A z g)
    (T : Table W I R n) (k : Fin u → I) :
    mean (Hybrid.inds u fun _ => drawA d n) (fun a =>
      selectedRate (shortScheme sample encode decode T) z (A T) g
        (fun i => keyPair sample (a i) (T (.inl (k i))).1)) =
      givenLabels M T k := by
  let r (i : Fin u) := empirical (fun t => M.failure (T (.inl (k i))) (T (.inr t)))
  let keys (a : Fin u → Mat d n n) (i : Fin u) :=
    keyPair sample (a i) (T (.inl (k i))).1
  exact average_game (z := z) (g := g) (shortScheme sample encode decode T) (A T) r
    (Hybrid.inds u fun _ => drawA d n) keys M.μ
    (fun w => choose M w (fun j => T (.inl (k j))) (fun x => T (.inl x)) (fun t => T (.inr t)))
    (fun a i => h.failure_eq T (a i) (T (.inl (k i)))) (h.output_eq T k)

private theorem mean_congr {X : Type} {i j : Fintype X} {f g : X → ℝ}
    (h : ∀ x, f x = g x) : @DeferredSampling.mean X i f = @DeferredSampling.mean X j g := by
  rw [Subsingleton.elim i j, funext h]

theorem Actual.rate_eq (h : Actual M sample encode decode A z g) :
    DeferredSampling.mean (fun T : Table W I R n =>
      mean (shortKeys sample T u) (selectedRate (shortScheme sample encode decode T) z (A T) g)) =
      actualRate M := by
  refine Eq.trans ?_ (labels_mean M)
  refine mean_congr ?_
  intro T
  refine Eq.trans (short_mean sample T (selectedRate (shortScheme sample encode decode T)
    z (A T) g)) ?_
  exact mean_congr (h.for_table T)

end
end GHS25.Selector.SeedPrefix
