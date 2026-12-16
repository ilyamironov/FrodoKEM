import SecurityProofs.AppendixC.Theorem1TightEq3
import SecurityProofs.PKE.Theorem3MultiUser

/-! # Tagged CCA bounds for a supplied algebraic FrodoPKE realization

`indCPA_eq_realMulti` compiles a legal base test into an adaptive tree for
Theorem 3. Each bound below uses the compiled recovery and overlap tests
of the same CCA adversary against tagged U over untagged ST. The final
hash includes the public key, while the coin oracle is `G(m, salt)`.
Matrix LWE charges each test separately. At Frodo dimensions each test
has uniform-secret LWE coefficients `16u` for its column distinguisher
and `16u · cap` for its row distinguisher.

All statements require the caller to supply `FrodoRealization`, including
its public-key and encryption laws. This file supplies no instance for the
specification. The profile parameter fixes dimensions only. Neither the
key-tagged transform nor the law of a uniform public matrix establishes
the corresponding claim for the byte-level FrodoKEM scheme.

The two same-law bounds require no change of measure. The separate
`tight_frodo_cca_eq3_matrix_lwe` additionally assumes both shared-kernel
identities. The tape laws and number of draws are free parameters unless
the caller establishes these identities for the proposed noise switch. -/

namespace Frodo.Security.Theorem1TightFrodo

open Frodo OracleSpec OracleComp USimulation PKE.Rectangular Theorem3MultiUser
open Games (PublicOracles PublicComp cpaSpec runROM indAdvantage searchAdvantage)
open STChallenge UChallenge
open Frodo.KEM (Profile)
open scoped Classical ENNReal

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

section SPMFHelpers

private def spmfRun {α : Type} (p : OptionT PMF α) : PMF (Option α) := OptionT.run p

private theorem spmfRun_pure {α : Type} (a : α) :
    spmfRun (evalDist (pure a : ProbComp α)) = PMF.pure (some a) := by
  ext x; cases x with
  | none => change probFailure (pure a : ProbComp α) = _; simp
  | some b => change probOutput (pure a : ProbComp α) b = _; simp [eq_comm]

private theorem spmfRun_failure {α : Type} :
    spmfRun (evalDist (failure : ProbComp α)) = PMF.pure none := by
  ext x; cases x with
  | none => change probFailure (failure : ProbComp α) = _; simp
  | some b => change probOutput (failure : ProbComp α) b = _; simp

private theorem spmfRun_bind {α β : Type} (d : ProbComp α) (f : α → ProbComp β) :
    spmfRun (evalDist (d >>= f)) =
      (spmfRun (evalDist d)).bind fun oa => match oa with
        | none => PMF.pure none
        | some a => spmfRun (evalDist (f a)) := by
  ext y
  unfold spmfRun
  rw [evalDist_bind]
  simp only [Bind.bind, OptionT.bind, OptionT.run, PMF.bind_apply]
  apply tsum_congr; intro oa
  cases oa <;> rfl

private theorem spmfRun_select (α : Type) [Fintype α] [Nonempty α] [SelectableType α] :
    spmfRun (evalDist ($ᵗ α : ProbComp α)) = (PMF.uniformOfFintype α).map some := by
  ext x
  cases x with
  | none =>
    change probFailure ($ᵗ α : ProbComp α) = ((PMF.uniformOfFintype α).map some) none
    simp [PMF.map_apply]
  | some a =>
    change probOutput ($ᵗ α : ProbComp α) a = ((PMF.uniformOfFintype α).map some) (some a)
    simp only [probOutput_uniformOfFintype, PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]
    simp

private theorem spmfRun_games_uniform (α : Type) [Fintype α] [Nonempty α] :
    spmfRun (evalDist (Games.uniform α)) = (PMF.uniformOfFintype α).map some := by
  ext x
  cases x with
  | none =>
    change probFailure (Games.uniform α) = ((PMF.uniformOfFintype α).map some) none
    simp [Games.uniform, PMF.map_apply]
  | some a =>
    change probOutput (Games.uniform α) a = ((PMF.uniformOfFintype α).map some) (some a)
    simp only [Games.uniform, probOutput_uniformOfFintype, PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]
    simp

private theorem spmfRun_unif_query (m : ℕ) (u : Unit) :
    spmfRun (evalDist (liftM (query (spec := unifSpec) m u) : ProbComp (Fin (m + 1)))) =
      (PMF.uniformOfFintype (Fin (m + 1))).map some := by
  ext x
  cases x with
  | none =>
    change probFailure (liftM (query (spec := unifSpec) m u) : ProbComp (Fin (m + 1))) = _
    rw [probFailure_query]; simp [PMF.map_apply]
  | some a =>
    change probOutput (liftM (query (spec := unifSpec) m u) : ProbComp (Fin (m + 1))) a = _
    simp only [probOutput_query, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]
    simp

private theorem spmfRun_bind_of_map_some {α β : Type} (d : ProbComp α) (f : α → ProbComp β)
    (μ : PMF α) (hd : spmfRun (evalDist d) = μ.map some) :
    spmfRun (evalDist (d >>= f)) = μ.bind (fun a => spmfRun (evalDist (f a))) := by
  rw [spmfRun_bind, hd, PMF.bind_map]; rfl

private theorem spmfRun_unit_select :
    spmfRun (evalDist ($ᵗ Unit : ProbComp Unit)) = (PMF.pure ()).map some := by
  rw [spmfRun_select Unit]
  congr 1; ext u; cases u; simp [PMF.uniformOfFintype_apply]

end SPMFHelpers

section FrodoBridge

variable {q n nb mb u : ℕ} [NeZero q] [NeZero nb] [NeZero mb]
variable {PK SK C Msg R : Type}
variable [Fintype PK] [DecidableEq PK] [Nonempty PK]
variable [Fintype SK] [Nonempty SK]
variable [Fintype C] [DecidableEq C] [Nonempty C]
variable [Fintype Msg] [DecidableEq Msg] [Nonempty Msg]
variable [Fintype R] [Nonempty R] [DecidableEq R]

/-- Abstract algebraic FrodoPKE interface matching `STU.Base`:
- `pkOf (A, B)` maps a Frodo public key `(A, B)` into `PK` (e.g. identity or byte serialization),
- `ctOf (B', C)` maps an algebraic ciphertext `(B', C)` into `C` (e.g. identity or byte serialization),
- `keygen` outputs a public key distributed identically to `(realDesign χ n nb).map (fun X => pkOf (X.1, columns X.2))`,
- `enc (pkOf (A, B)) m r = ctOf (body (encRows (A, Bᵀ) r) (encode m))` where uniform `r : R`
  induces the exact `inds mb (lweRow χ (A, Bᵀ))` distribution.

The last condition is a finite sampling assumption. Every output mass of
`encRows` must be an integer multiple of `1 / |R|`. A finite approximation
to a rounded Gaussian does not establish this law for the exact Gaussian. -/
structure FrodoRealization (q n nb mb : ℕ) [NeZero q] (PK SK C Msg R : Type)
    [Fintype R] [Nonempty R] (χ : PMF (ZMod q)) (encode : Msg → Mat q mb nb) where
  pke : STU.Base PK SK C Msg R
  pkOf : Mat q n n × Mat q n nb → PK
  ctOf : Body q n nb mb → C
  keygen_total : probFailure pke.keygen = 0
  pk_law : (spmfRun (evalDist pke.keygen)).map (Option.map Prod.fst) =
      (realDesign χ n nb).map (fun X => some (pkOf (X.1, columns X.2)))
  encRows : Design q n nb → R → (Fin mb → Row q n nb)
  enc_eq : ∀ (X : Design q n nb) (m : Msg) (r : R),
      pke.enc (pkOf (X.1, columns X.2)) m r = ctOf (body (encRows X r) (encode m))
  enc_law : ∀ (X : Design q n nb),
      (PMF.uniformOfFintype R).map (encRows X) = Hybrid.inds mb (fun _ => lweRow χ X)

/-- Compile any `Lemma2.BaseTest` (an `OracleComp` over `PublicOracles Trivial ++ₒ cpaSpec`)
directly into a `Theorem3MultiUser.AdaptiveTree`. -/
def compileToTree (ctOf : Body q n nb mb → C) :
    OracleComp (PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) Bool →
      AdaptiveTree q n nb mb u Msg :=
  fun P => P.construct'
    (fun out => .done out)
    (fun i => match i with
      | .inl (.inl m) => fun _ _ k => .sample (PMF.uniformOfFintype (Fin (m + 1))) k
      | .inl (.inr ()) => fun _ _ k => k ()
      | .inr () => fun x _ k => .challenge x.1 x.2.1 x.2.2 (fun ct => k (ctOf ct)))
    (.done false)

def baseTestToAdaptive {χ : PMF (ZMod q)} {encode : Msg → Mat q mb nb}
    (F : FrodoRealization q n nb mb PK SK C Msg R χ encode)
    (B : Lemma2.BaseTest u PK Msg C) :
    AdaptiveAdversary q n nb mb u Msg :=
  fun As Bs => compileToTree F.ctOf (B (fun j => F.pkOf (As j, Bs j)))

private theorem compileToTree_pure (ctOf : Body q n nb mb → C) (out : Bool) :
    compileToTree (q := q) (n := n) (nb := nb) (mb := mb) (u := u) (Msg := Msg) ctOf (pure out) = .done out := rfl

private theorem compileToTree_coin (ctOf : Body q n nb mb → C) (m : ℕ) (t : Unit)
    (k : Fin (m + 1) → OracleComp (PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) Bool) :
    compileToTree (q := q) (n := n) (nb := nb) (mb := mb) (u := u) (Msg := Msg) ctOf
      (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) (.inl (.inl m)) t) >>= k) =
      .sample (PMF.uniformOfFintype (Fin (m + 1))) (fun a => compileToTree ctOf (k a)) := rfl

private theorem compileToTree_triv (ctOf : Body q n nb mb → C) (t : Unit)
    (k : Unit → OracleComp (PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) Bool) :
    compileToTree (q := q) (n := n) (nb := nb) (mb := mb) (u := u) (Msg := Msg) ctOf
      (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) (.inl (.inr ())) t) >>= k) =
      compileToTree ctOf (k ()) := rfl

private theorem compileToTree_chal (ctOf : Body q n nb mb → C) (j : Fin u) (m₀ m₁ : Msg)
    (k : C → OracleComp (PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) Bool) :
    compileToTree (q := q) (n := n) (nb := nb) (mb := mb) (u := u) (Msg := Msg) ctOf
      (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) (.inr ()) (j, m₀, m₁)) >>= k) =
      .challenge j m₀ m₁ (fun ct => compileToTree ctOf (k (ctOf ct))) := rfl

/-- Helper: independence of `runAdaptive` from already-consumed slots `< used j`. -/
private theorem runAdaptive_unused_ext {c : ℕ} (encode : Msg → Mat q mb nb) (b : Bool)
    (rs₁ rs₂ : Fin u → UserRows q n nb mb c) (used : Fin u → ℕ)
    (heq : ∀ j (k : Fin c), used j ≤ k.1 → rs₁ j k = rs₂ j k)
    (T : AdaptiveTree q n nb mb u Msg) :
    runAdaptive encode b rs₁ used T = runAdaptive encode b rs₂ used T := by
  induction T generalizing used with
  | done out => rfl
  | sample d k ih =>
      simp only [runAdaptive]
      apply congrArg d.bind; funext a; exact ih a used heq
  | challenge j m₀ m₁ k ih =>
      simp only [runAdaptive]
      by_cases h : used j < c
      · simp only [h, ↓reduceDIte]
        have hslot : rs₁ j ⟨used j, h⟩ = rs₂ j ⟨used j, h⟩ := heq j ⟨used j, h⟩ le_rfl
        rw [hslot]
        apply ih
        intro j' k' hk'
        apply heq j' k'
        by_cases hj : j' = j
        · subst hj; simp only [Function.update_self] at hk'; omega
        · simpa [Function.update_of_ne hj] using hk'
      · simp only [h, ↓reduceDIte]

/-- Coordinate resampling lemma for `Hybrid.inds`. -/
private theorem inds_coord_resample {m : ℕ} {γ Z : Type} (ν : Fin m → PMF γ) (i : Fin m)
    (g : (Fin m → γ) → γ → PMF Z) :
    (Hybrid.inds m ν).bind (fun v => g v (v i)) =
    (ν i).bind fun x => (Hybrid.inds m ν).bind fun v => g (Function.update v i x) x := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [Hybrid.inds, PMF.bind_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero]
      apply congrArg (ν 0).bind; funext x
      conv_rhs => rw [PMF.bind_comm (ν 0)]
      apply congrArg (Hybrid.inds m (fun r => ν r.succ)).bind; funext t
      have hupd : ∀ a : γ, Function.update (Fin.cons (α := fun _ => γ) a t) (0 : Fin (m + 1)) x =
          Fin.cons (α := fun _ => γ) x t := fun a => by
        funext r
        by_cases hr : r = 0
        · subst hr; simp only [Function.update_self, Fin.cons_zero]
        · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hr
          simp only [Function.update_of_ne (Fin.succ_ne_zero s), Fin.cons_succ]
      conv_rhs => arg 2; ext a; rw [hupd a]
      rw [PMF.bind_const]
    · intro i'
      simp only [Hybrid.inds, PMF.bind_bind, PMF.bind_map, Function.comp_def, Fin.cons_succ]
      have hlhs : ((ν 0).bind fun a => (Hybrid.inds m (fun r => ν r.succ)).bind fun v =>
            g (Fin.cons (α := fun _ => γ) a v) (v i')) =
          (ν 0).bind fun a => (ν i'.succ).bind fun x => (Hybrid.inds m (fun r => ν r.succ)).bind fun t =>
            g (Fin.cons (α := fun _ => γ) a (Function.update t i' x)) x :=
        congrArg (ν 0).bind (funext fun a => ih (fun r => ν r.succ) i' (fun t x => g (Fin.cons (α := fun _ => γ) a t) x))
      refine hlhs.trans ?_
      rw [PMF.bind_comm (ν 0)]
      apply congrArg (ν i'.succ).bind; funext x
      apply congrArg (ν 0).bind; funext a
      apply congrArg (Hybrid.inds m (fun r => ν r.succ)).bind; funext t
      have hupd : Function.update (Fin.cons (α := fun _ => γ) a t) i'.succ x =
          Fin.cons (α := fun _ => γ) a (Function.update t i' x) := by
        funext r
        by_cases hr : r = 0
        · subst hr; simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm, Fin.cons_zero]
        · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hr
          by_cases hs : s = i'
          · subst hs; simp only [Function.update_self, Fin.cons_succ]
          · simp only [Function.update_of_ne (fun h => hs (Fin.succ_inj.mp h)), Fin.cons_succ, Function.update_of_ne hs]
      rw [hupd]

/-- Updating one slot `(j, idx)` of `inds u (fun j' => inds c (fun _ => μ j'))` equals
independently sampling that slot from `μ j` and the rest from the full product. -/
private theorem inds_user_slot_resample {c : ℕ} {α Z : Type} (μ : Fin u → PMF α)
    (j : Fin u) (idx : Fin c) (f : (Fin u → Fin c → α) → α → PMF Z) :
    (Hybrid.inds u (fun j' => Hybrid.inds c (fun _ => μ j'))).bind (fun rs => f rs (rs j idx)) =
    (μ j).bind fun x =>
      (Hybrid.inds u (fun j' => Hybrid.inds c (fun _ => μ j'))).bind fun rs =>
        f (fun j' k' => if j' = j ∧ k' = idx then x else rs j' k') x := by
  rw [inds_coord_resample (fun j' => Hybrid.inds c (fun _ => μ j')) j (fun rs row => f rs (row idx))]
  rw [inds_coord_resample (fun _ : Fin c => μ j) idx (fun row x =>
    (Hybrid.inds u (fun j' => Hybrid.inds c (fun _ => μ j'))).bind fun rs => f (Function.update rs j row) x)]
  apply congrArg (μ j).bind; funext x
  rw [PMF.bind_comm (Hybrid.inds c (fun _ => μ j))]
  symm
  rw [inds_coord_resample (fun j' => Hybrid.inds c (fun _ => μ j')) j
    (fun rs _ => f (fun j' k' => if j' = j ∧ k' = idx then x else rs j' k') x)]
  rw [PMF.bind_comm (Hybrid.inds c (fun _ => μ j))]
  apply congrArg (Hybrid.inds u _).bind; funext rs
  apply congrArg (Hybrid.inds c _).bind; funext row
  congr 1; funext j' k'
  by_cases hj : j' = j
  · subst hj; by_cases hk : k' = idx <;> simp [hk]
  · simp [hj]

/-- On `Trivial = Unit →ₒ Unit`, any two caches produce the exact same `spmfRun (evalDist _)`. -/
private theorem close_trivial_cache_irrel (c₁ c₂ : UChallenge.Cache Unit Unit) (Q : PublicComp STBaseIND.Trivial Bool) :
    spmfRun (evalDist (close c₁ Q)) = spmfRun (evalDist (close c₂ Q)) := by
  induction Q using OracleComp.inductionOn generalizing c₁ c₂ with
  | pure y => rfl
  | failure => rfl
  | query_bind j y k ih =>
      rcases j with m | ⟨⟩
      · change spmfRun (evalDist (close c₁ ((liftM (liftM (query (spec := unifSpec) m y) : ProbComp _)) >>= k))) =
            spmfRun (evalDist (close c₂ ((liftM (liftM (query (spec := unifSpec) m y) : ProbComp _)) >>= k)))
        rw [close_draw, close_draw, spmfRun_bind_of_map_some _ _ _ (spmfRun_unif_query m y),
            spmfRun_bind_of_map_some _ _ _ (spmfRun_unif_query m y)]
        apply congrArg (PMF.uniformOfFintype (Fin (m + 1))).bind; funext v; exact ih v c₁ c₂
      · change spmfRun (evalDist (close c₁ (UChallenge.read y >>= k))) =
            spmfRun (evalDist (close c₂ (UChallenge.read y >>= k)))
        have hstep (c : UChallenge.Cache Unit Unit) :
            spmfRun (evalDist (close c (UChallenge.read y >>= k))) =
            spmfRun (evalDist (close (c.cacheQuery () y ()) (k ()))) := by
          cases h : c () y with
          | some u =>
            cases u
            rw [close_hit c y () h]
            have hc : c.cacheQuery () y () = c := by
              funext i x; cases i; cases x; cases y
              change (if () = () then some () else c () ()) = c () ()
              simp [h]
            rw [hc]
          | none =>
            rw [close_miss c y h, spmfRun_bind_of_map_some _ _ _ spmfRun_unit_select, PMF.pure_bind]
            rfl
        rw [hstep c₁, hstep c₂]
        exact ih () _ _

/-- Core step: for fixed keys `X`, bit `b`, and any `OracleComp` program `P`, the `none`-free
`some true` mass of `Games.play (cpaHandler (STBaseIND.plain F.pke))` equals
the `(g == b)` mass of `runAdaptive` averaged over `inds u (realUserRows)`! -/
private theorem play_eq_runAdaptive {c : ℕ} [SelectableType R]
    {χ : PMF (ZMod q)} {encode : Msg → Mat q mb nb}
    (F : FrodoRealization q n nb mb PK SK C Msg R χ encode)
    (X : Fin u → Design q n nb) (b : Bool)
    (P : OracleComp (PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C) Bool)
    (h : Counter u c) :
    let pub : Fin u → PK := fun j => F.pkOf ((X j).1, columns (X j).2)
    spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
      (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) P h >>= fun v => pure (v.1 == b)))) none = 0 →
    spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
      (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) P h >>= fun v => pure (v.1 == b)))) (some true) =
    ((Hybrid.inds u (fun j => realUserRows χ mb c (X j))).bind fun rs =>
      (runAdaptive encode b rs (fun j => (h.entries j).length) (compileToTree F.ctOf P)).map (fun g => g == b)) true := by
  intro pub
  induction P using OracleComp.inductionOn generalizing h with
  | pure out =>
      intro _
      have hplay : close (∅ : UChallenge.Cache Unit Unit)
          (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) (pure out) h >>= fun v => pure (v.1 == b)) =
          pure (out == b) := by
        simp [Games.play, close, StateT.run'_eq, StateT.run_pure, simulateQ_pure, pure_bind]
      rw [hplay, spmfRun_pure]
      simp only [compileToTree_pure, runAdaptive, PMF.pure_map, PMF.bind_const]
      cases hEq : (out == b) <;> simp [hEq]
  | failure =>
      intro hnone
      have hplay : close (∅ : UChallenge.Cache Unit Unit)
          (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) failure h >>= fun v => pure (v.1 == b)) =
          failure := by
        simp [Games.play, close, StateT.run'_eq, StateT.run_failure', simulateQ_failure]
      rw [hplay, spmfRun_failure] at hnone
      simp at hnone
  | query_bind i x k ih =>
      rcases i with (m | ⟨⟩) | ⟨⟩
      · intro hnone
        have hstep : spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
            (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
              (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                (.inl (.inl m)) x) >>= k) h >>= fun v => pure (v.1 == b)))) =
            (PMF.uniformOfFintype (Fin (m + 1))).bind fun a =>
              spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) (k a) h >>= fun v => pure (v.1 == b)))) := by
          have hp := STChallenge.play_public (STBaseIND.plain F.pke) pub b h (.inl m) x k
          change spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
            (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
              (OracleComp.lift (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                (.inl (.inl m)) x) >>= k) h >>= fun v => pure (v.1 == b)))) = _
          rw [hp, bind_assoc]
          change spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
            ((liftM (liftM (query (spec := unifSpec) m x) : ProbComp _)) >>= _))) = _
          rw [close_draw]
          exact spmfRun_bind_of_map_some _ _ _ (spmfRun_unif_query m x)
        rw [hstep] at hnone ⊢
        rw [PMF.bind_apply] at hnone ⊢
        erw [compileToTree_coin]
        simp only [runAdaptive, PMF.map_bind]
        rw [PMF.bind_comm, PMF.bind_apply]
        apply tsum_congr; intro a
        congr 1
        apply ih a h
        have hpos : (PMF.uniformOfFintype (Fin (m + 1)) a) ≠ 0 := by
          simp [PMF.uniformOfFintype_apply]
        have hzero := (ENNReal.tsum_eq_zero.mp hnone) a
        exact (mul_eq_zero.mp hzero).resolve_left hpos
      · intro hnone
        have hstep : spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
            (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
              (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                (.inl (.inr ())) x) >>= k) h >>= fun v => pure (v.1 == b)))) =
            spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
              (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) (k ()) h >>= fun v => pure (v.1 == b)))) := by
          have hp := STChallenge.play_public (STBaseIND.plain F.pke) pub b h (.inr ()) x k
          change spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
            (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
              (OracleComp.lift (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                (.inl (.inr ())) x) >>= k) h >>= fun v => pure (v.1 == b)))) = _
          rw [hp, bind_assoc]
          cases x
          have hread := close_miss (∅ : UChallenge.Cache Unit Unit) () rfl (fun y =>
              Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) (k y) h >>= fun v => pure (v.1 == b))
          refine (congrArg (fun p => spmfRun (evalDist p)) hread).trans ?_
          rw [spmfRun_bind_of_map_some _ _ _ spmfRun_unit_select, PMF.pure_bind]
          exact close_trivial_cache_irrel _ _ _
        rw [hstep] at hnone ⊢
        rw [compileToTree_triv]
        exact ih () h hnone
      · obtain ⟨j, m₀, m₁⟩ := x
        intro hnone
        by_cases room : (h.entries j).length < c
        · have hstep : spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
              (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
                (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                  (.inr ()) (j, m₀, m₁)) >>= k) h >>= fun v => pure (v.1 == b)))) =
              (PMF.uniformOfFintype R).bind fun r =>
                let ct := F.pke.enc (pub j) (if b then m₁ else m₀) r
                spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                  (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) (k ct)
                    (h.record j () room) >>= fun v => pure (v.1 == b)))) := by
            have hp := STChallenge.play_challenge (STBaseIND.plain F.pke) pub b h j m₀ m₁ room k
            change spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
              (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
                (OracleComp.lift (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                  (.inr ()) (j, m₀, m₁)) >>= k) h >>= fun v => pure (v.1 == b)))) = _
            rw [hp]
            simp only [STBaseIND.plain, Games.PKE.enc, bind_assoc, pure_bind, close_draw]
            exact spmfRun_bind_of_map_some _ _ _ (spmfRun_select R)
          rw [hstep] at hnone ⊢
          let idx : Fin c := ⟨(h.entries j).length, room⟩
          have hrhs :
              ((Hybrid.inds u (fun j' => realUserRows χ mb c (X j'))).bind fun rs =>
                (runAdaptive encode b rs (fun j' => (h.entries j').length)
                  (compileToTree F.ctOf (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                    (.inr ()) (j, m₀, m₁)) >>= k))).map (fun g => g == b)) =
              (Hybrid.inds mb (fun _ => lweRow χ (X j))).bind fun row =>
                let ct := F.ctOf (body row (encode (if b then m₁ else m₀)))
                (Hybrid.inds u (fun j' => realUserRows χ mb c (X j'))).bind fun rs =>
                  (runAdaptive encode b rs (fun j' => ((h.record j () room).entries j').length)
                    (compileToTree F.ctOf (k ct))).map (fun g => g == b) := by
            rw [compileToTree_chal]
            have hunfold : ∀ rs : Fin u → UserRows q n nb mb c,
                (runAdaptive encode b rs (fun j' => (h.entries j').length)
                  (.challenge j m₀ m₁ (fun ct => compileToTree F.ctOf (k (F.ctOf ct))))).map (fun g => g == b) =
                (runAdaptive encode b rs
                  (Function.update (fun j' => (h.entries j').length) j ((h.entries j).length + 1))
                  (compileToTree F.ctOf (k (F.ctOf (body (rs j idx) (encode (if b then m₁ else m₀))))))).map (fun g => g == b) := by
              intro rs; simp [runAdaptive, room, idx]
            simp_rw [hunfold]
            unfold realUserRows
            rw [inds_user_slot_resample (fun j' => Hybrid.inds mb (fun _ => lweRow χ (X j'))) j idx
              (fun rs row => (runAdaptive encode b rs
                (Function.update (fun j' => (h.entries j').length) j ((h.entries j).length + 1))
                (compileToTree F.ctOf (k (F.ctOf (body row (encode (if b then m₁ else m₀))))))).map (fun g => g == b))]
            apply congrArg (Hybrid.inds mb _).bind; funext row
            apply congrArg (Hybrid.inds u _).bind; funext rs
            have hlen_eq : Function.update (fun j' => (h.entries j').length) j ((h.entries j).length + 1) =
                fun j' => ((h.record j () room).entries j').length := by
              funext j'
              by_cases hj : j' = j
              · subst hj; simp [Games.Hist.record]
              · simp [Games.Hist.record, hj]
            rw [hlen_eq]
            congr 1
            apply runAdaptive_unused_ext
            intro j' k' hk'
            by_cases hjk : j' = j ∧ k' = idx
            · rcases hjk with ⟨rfl, rfl⟩
              simp [Games.Hist.record, idx] at hk'
            · simp [hjk]
          rw [hrhs, ← F.enc_law (X j), PMF.bind_map]
          rw [PMF.bind_apply] at hnone ⊢
          rw [PMF.bind_apply]
          apply tsum_congr; intro r
          congr 1
          have hct_eq : F.pke.enc (pub j) (if b then m₁ else m₀) r =
              F.ctOf (body (F.encRows (X j) r) (encode (if b then m₁ else m₀))) := F.enc_eq (X j) _ r
          have hpos : PMF.uniformOfFintype R r ≠ 0 := by
            simp [PMF.uniformOfFintype_apply]
          have hzero := (ENNReal.tsum_eq_zero.mp hnone) r
          have h0 := (mul_eq_zero.mp hzero).resolve_left hpos
          have hih := ih (F.pke.enc (pub j) (if b then m₁ else m₀) r) (h.record j () room) h0
          simpa only [hct_eq] using! hih
        · have hplay : close (∅ : UChallenge.Cache Unit Unit)
              (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
                (liftM (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                  (.inr ()) (j, m₀, m₁)) >>= k) h >>= fun v => pure (v.1 == b)) =
              failure := by
            have hp := SaltPostprocess.play_full (STBaseIND.plain F.pke) pub b h j m₀ m₁ room k
            change close (∅ : UChallenge.Cache Unit Unit)
              (Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b)
                (OracleComp.lift (query (spec := PublicOracles STBaseIND.Trivial ++ₒ cpaSpec u Msg C)
                  (.inr ()) (j, m₀, m₁)) >>= k) h >>= fun v => pure (v.1 == b)) = failure
            rw [hp]
            simp [close, StateT.run'_eq, StateT.run_failure', simulateQ_failure]
          rw [hplay, spmfRun_failure] at hnone
          simp at hnone

/-- **Exact Bridge (`Lemma2.experiment` = `Theorem3MultiUser.realMulti`):**
For any legal `Lemma2.BaseTest` against any `FrodoRealization`, its `IND_{c, u}-CPA`
advantage equals the `Theorem3MultiUser.realMulti` advantage of its compiled `AdaptiveAdversary`! -/
theorem indCPA_eq_realMulti {c : ℕ} [SelectableType R]
    {χ : PMF (ZMod q)} {encode : Msg → Mat q mb nb}
    (F : FrodoRealization q n nb mb PK SK C Msg R χ encode)
    (B : Lemma2.BaseTest u PK Msg C)
    (legalB : probFailure (Lemma2.experiment F.pke c B) = 0) :
    indAdvantage (Lemma2.experiment F.pke c B) legalB =
      2 * |Hybrid.win (realMulti (c := c) χ
            (adaptiveJudge (c := c) (baseTestToAdaptive F B) encode)) - 1 / 2| := by
  have hnone : spmfRun (evalDist (Lemma2.experiment F.pke c B)) none = 0 := legalB
  have hadv : indAdvantage (Lemma2.experiment F.pke c B) legalB =
      2 * |(spmfRun (evalDist (Lemma2.experiment F.pke c B)) (some true)).toReal - 1 / 2| :=
    Games.indAdvantage_eq (Lemma2.experiment F.pke c B) legalB
  rw [hadv]
  congr 2; congr 1
  unfold Hybrid.win
  congr 1
  have hexp : spmfRun (evalDist (Lemma2.experiment F.pke c B)) =
      Frodo.Security.PKE.coin.bind fun b =>
        (Hybrid.inds u (fun _ => realDesign χ n nb)).bind fun X =>
          spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
            (Games.play (Games.cpaHandler (STBaseIND.plain F.pke)
              (fun j => F.pkOf ((X j).1, columns (X j).2)) b)
              (B (fun j => F.pkOf ((X j).1, columns (X j).2)))
              (Games.Hist.empty : Counter u c) >>= fun v => pure (v.1 == b)))) := by
    unfold Lemma2.experiment
    change spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit) (Games.indCPA (STBaseIND.plain F.pke) u c B))) = _
    simp only [Games.indCPA, close_draw]
    rw [spmfRun_bind_of_map_some _ _ Frodo.Security.PKE.coin
      (by simpa [Frodo.Security.PKE.coin] using spmfRun_games_uniform Bool)]
    apply congrArg Frodo.Security.PKE.coin.bind; funext b
    have hdraw : ∀ (m : ℕ) (f : (Fin m → PK) → PublicComp STBaseIND.Trivial Bool),
        spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
          (Games.drawKeys (liftM F.pke.keygen) m >>= fun ks => f (fun j => (ks j).1)))) =
        (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
          spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit) (f (fun j => F.pkOf ((X j).1, columns (X j).2))))) := by
      intro m
      induction m with
      | zero =>
        intro f
        simp only [Games.drawKeys, Hybrid.inds, pure_bind, PMF.pure_bind]
        apply congrArg (fun p => spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit) (f p))))
        funext i; exact i.elim0
      | succ m ih =>
        intro f
        simp only [Games.drawKeys, Hybrid.inds, bind_assoc, pure_bind, close_draw]
        rw [spmfRun_bind]
        have hEq1 : (spmfRun (evalDist F.pke.keygen)).bind
            (fun ok => match ok with
              | none => PMF.pure none
              | some k => spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                  (Games.drawKeys (liftM F.pke.keygen) m >>= fun ks =>
                    f (fun j => (Fin.cases (motive := fun _ => PK × SK) k ks j).1))))) =
            (spmfRun (evalDist F.pke.keygen)).bind
              (fun ok => match ok with
                | none => PMF.pure none
                | some k => (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                    spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                      (f (Fin.cases (motive := fun _ => PK) k.1 fun j => F.pkOf ((X j).1, columns (X j).2)))))) := by
          apply congrArg (spmfRun (evalDist F.pke.keygen)).bind; funext ok
          cases ok with
          | none => rfl
          | some k =>
            have hfn : (fun ks : Fin m → PK × SK => f (fun j => (Fin.cases (motive := fun _ => PK × SK) k ks j).1)) =
                (fun ks : Fin m → PK × SK => f (Fin.cases (motive := fun _ => PK) k.1 (fun j => (ks j).1))) := by
              funext ks; congr 1; funext j
              by_cases hj : j = 0
              · subst hj; rfl
              · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hj; rfl
            have hcongr : spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                (Games.drawKeys (liftM F.pke.keygen) m >>= fun ks =>
                  f (fun j => (Fin.cases (motive := fun _ => PK × SK) k ks j).1)))) =
                spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                (Games.drawKeys (liftM F.pke.keygen) m >>= fun ks =>
                  f (Fin.cases (motive := fun _ => PK) k.1 (fun j => (ks j).1))))) :=
              congrArg (fun g => spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                (Games.drawKeys (liftM F.pke.keygen) m >>= g)))) hfn
            exact hcongr.trans (ih (fun ks => f (Fin.cases (motive := fun _ => PK) k.1 ks)))
        have hstep : (spmfRun (evalDist F.pke.keygen)).bind
            (fun ok => match ok with
              | none => PMF.pure none
              | some k => (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                  spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                    (f (Fin.cases (motive := fun _ => PK) k.1 fun j => F.pkOf ((X j).1, columns (X j).2)))))) =
            (realDesign χ n nb).bind fun X₀ =>
              (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                  (f (Fin.cases (motive := fun _ => PK) (F.pkOf (X₀.1, columns X₀.2)) fun j => F.pkOf ((X j).1, columns (X j).2))))) := by
          have hmap : ((spmfRun (evalDist F.pke.keygen)).map (Option.map Prod.fst)).bind
              (fun opk => match opk with
                | none => PMF.pure none
                | some pk => (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                    spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                      (f (Fin.cases (motive := fun _ => PK) pk fun j => F.pkOf ((X j).1, columns (X j).2)))))) =
              (spmfRun (evalDist F.pke.keygen)).bind
                (fun ok => match ok with
                  | none => PMF.pure none
                  | some k => (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                      spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                        (f (Fin.cases (motive := fun _ => PK) k.1 fun j => F.pkOf ((X j).1, columns (X j).2)))))) := by
            rw [PMF.bind_map]
            apply congrArg (spmfRun (evalDist F.pke.keygen)).bind; funext ok
            cases ok <;> rfl
          rw [← hmap, F.pk_law, PMF.bind_map]; rfl
        have htail :
            ((realDesign χ n nb).bind fun X₀ =>
              (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                  (f (Fin.cases (motive := fun _ => PK) (F.pkOf (X₀.1, columns X₀.2)) fun j => F.pkOf ((X j).1, columns (X j).2)))))) =
            (realDesign χ n nb).bind fun X₀ =>
              (Hybrid.inds m (fun _ => realDesign χ n nb)).bind fun X =>
                spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
                  (f fun j => F.pkOf ((Fin.cons (α := fun _ => Design q n nb) X₀ X j).1,
                    columns (Fin.cons (α := fun _ => Design q n nb) X₀ X j).2)))) := by
          apply congrArg (realDesign χ n nb).bind; funext X₀
          apply congrArg (Hybrid.inds m _).bind; funext X
          apply congrArg (fun p => spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit) (f p))))
          funext i
          by_cases hi : i = 0
          · subst hi; simp
          · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hi; simp
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        convert hEq1.trans (hstep.trans htail) using 2
        funext ok; cases ok <;> rfl
    exact hdraw u (fun pub => Games.play (Games.cpaHandler (STBaseIND.plain F.pke) pub b) (B pub)
      (Games.Hist.empty : Counter u c) >>= fun v => pure (v.1 == b))
  rw [hexp] at hnone ⊢
  unfold realMulti adaptiveJudge adaptiveBranch baseTestToAdaptive
  rw [PMF.bind_comm Frodo.Security.PKE.coin] at hnone ⊢
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr; intro X
  by_cases hX : (Hybrid.inds u (fun _ => realDesign χ n nb)) X = 0
  · simp [hX]
  · congr 1
    rw [PMF.bind_comm (Hybrid.inds u (fun j => realUserRows χ mb c (X j)))]
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr; intro b
    congr 1
    have hnoneX :
        (Frodo.Security.PKE.coin.bind fun b' => spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
          (Games.play (Games.cpaHandler (STBaseIND.plain F.pke)
            (fun j => F.pkOf ((X j).1, columns (X j).2)) b')
            (B (fun j => F.pkOf ((X j).1, columns (X j).2)))
            (Games.Hist.empty : Counter u c) >>= fun v => pure (v.1 == b'))))) none = 0 := by
      rw [PMF.bind_apply] at hnone
      have h0 := (ENNReal.tsum_eq_zero.mp hnone) X
      exact (mul_eq_zero.mp h0).resolve_left hX
    have hnoneXb :
        spmfRun (evalDist (close (∅ : UChallenge.Cache Unit Unit)
          (Games.play (Games.cpaHandler (STBaseIND.plain F.pke)
            (fun j => F.pkOf ((X j).1, columns (X j).2)) b)
            (B (fun j => F.pkOf ((X j).1, columns (X j).2)))
            (Games.Hist.empty : Counter u c) >>= fun v => pure (v.1 == b)))) none = 0 := by
      rw [PMF.bind_apply] at hnoneX
      have h0 := (ENNReal.tsum_eq_zero.mp hnoneX) b
      have hbpos : Frodo.Security.PKE.coin b ≠ 0 := by simp [Frodo.Security.PKE.coin, PMF.uniformOfFintype_apply]
      exact (mul_eq_zero.mp h0).resolve_left hbpos
    have hplay := play_eq_runAdaptive (q := q) (n := n) (nb := nb) (mb := mb) (u := u)
      F X b (B (fun j => F.pkOf ((X j).1, columns (X j).2))) (Games.Hist.empty : Counter u c) hnoneXb
    have hzero : (fun j : Fin u => ((Games.Hist.empty : Counter u c).entries j).length) = (fun _ => 0) :=
      funext fun _ => rfl
    rw [hzero] at hplay
    exact hplay

/-! ## Theorem 1 for the tagged transform, assuming the realization laws -/

variable {Salt K X_noise : Type}
variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
variable [Fintype K] [Nonempty K] [DecidableEq K]
variable [SelectableType Msg] [SelectableType Salt] [SelectableType R] [SelectableType K]
variable [∀ j : Unit ⊕ Unit, SelectableType ((Lemma4Tight.TagOracles PK Msg Salt C R K).range j)]
variable [∀ j : Unit ⊕ Unit, SelectableType ((STU.Oracles Msg Salt C R K).range j)]

/-- Matrix decision-LWE terms for one compiled IND-CPA test. -/
def matrixLoss (cap : ℕ) (χ : PMF (ZMod q)) (encode : Msg → Mat q mb nb)
    (B : AdaptiveAdversary q n nb mb u Msg) : ℝ :=
  let judge := adaptiveJudge (c := cap) B encode
  2 * multiMatrixColAdv u nb χ (matrixColTest χ judge) +
  2 * multiMatrixRowAdv u cap mb χ judge

private theorem indCPA_le_matrixLoss {cap : ℕ}
    {χ : PMF (ZMod q)} {encode : Msg → Mat q mb nb}
    (F : FrodoRealization q n nb mb PK SK C Msg R χ encode)
    (B : Lemma2.BaseTest u PK Msg C) (ok : probFailure (Lemma2.experiment F.pke cap B) = 0) :
    indAdvantage (Lemma2.experiment F.pke cap B) ok ≤
      matrixLoss cap χ encode (baseTestToAdaptive F B) := by
  rw [indCPA_eq_realMulti F B ok]
  exact Theorem3MultiUser.adaptive_matrix_bound cap χ (baseTestToAdaptive F B) encode

/-- Uniform-secret decision-LWE terms for one compiled IND-CPA test at
Frodo dimensions. Public columns are charged once per key. -/
def uniformSecretLoss [NeZero u] (p : Profile) (t cap : ℕ) [NeZero cap]
    (ψ : PMF (LWEBridge.Z p.d)) (encode : Msg → Mat (2 ^ p.d) 8 8)
    (B : AdaptiveAdversary (2 ^ p.d) p.n 8 8 u Msg) : ℝ :=
  let sel := Figure5IdealGenUniformSecret.selector p t
  let judge := adaptiveJudge (c := cap) B encode
  let cols := LWEBridge.columnTest p.d p.n (frodoColTest p (multiColDistinguisher ψ judge))
  let rows := LWEBridge.rowTest p.d p.n (frodoRowTest p (multiRowDistinguisher ψ judge))
  ((16 * u : ℕ) : ℝ) * LWEBridge.uniformSecretAdv ψ sel cols +
  ((16 * u * cap : ℕ) : ℝ) * LWEBridge.uniformSecretAdv ψ sel rows +
  ((16 * u + 16 * u * cap : ℕ) : ℝ) / (2 : ℝ) ^ t

/-- Same-law reduction for a realization satisfying the indicated Frodo
matrix laws. Each explicit IND-CPA test contributes its own LWE terms. -/
theorem tight_frodo_cca_same_law_matrix_lwe [NeZero u]
    {χ : PMF (ZMod q)} {encode : Msg → Mat q mb nb}
    (F : FrodoRealization q n nb mb PK SK C Msg R χ encode)
    (cap qG qF qD : ℕ) (dummy : Msg)
    (A : Lemma4Tight.Attack u PK Msg Salt C R K)
    (hg : ∀ pub, Within Lemma4Tight.gCost (A pub) qG)
    (hf : ∀ pub, Within Lemma4Tight.fCost (A pub) qF)
    (hd : ∀ pub, Within Lemma4Tight.dCost (A pub) qD)
    (salts : (u * cap) ^ 2 ≤ Fintype.card Salt)
    (legal : probFailure (runROM (Games.indCCA (Lemma4Tight.uTagged (K := K) F.pke) u cap A)) = 0) :
    let solver := Lemma4Tight.tightSolver (K := K) cap dummy A
    let recovery := baseTestToAdaptive F (Lemma2.winTest F.pke cap solver dummy)
    let overlap := baseTestToAdaptive F (Lemma2.hitTest F.pke cap solver dummy)
    indAdvantage (runROM (Games.indCCA (Lemma4Tight.uTagged (K := K) F.pke) u cap A)) legal ≤
      (matrixLoss cap χ encode recovery + matrixLoss cap χ encode overlap) +
      (6 * ((max 1 (qG + qF) : ℕ) : ℝ) + (qF : ℝ) + (cap : ℝ)) / Fintype.card Msg +
      1 / (Fintype.card Salt : ℝ) ^ 2 +
      ((u : ℝ) * (cap.choose 2 : ℝ) + (cap : ℝ) * (qD : ℝ)) /
        ((Fintype.card Msg : ℝ) * Fintype.card Salt) +
      (((u * cap : ℕ) : ℝ) + (if qF = 0 then 0 else ((qG + qF + u * cap : ℕ) : ℝ) * u)) *
        (STSecret.oneKeyFailure F.pke F.keygen_total).toReal +
      Lemma4Tight.pkCollision F.pke u := by
  intro solver recovery overlap
  have h := Theorem1TightEq3.tight_eq3_same_law (K := K) F.pke F.keygen_total
    cap qG qF qD dummy A hg hf hd salts legal
  have tests := add_le_add
    (indCPA_le_matrixLoss F _ (Lemma2.winTest_total F.pke F.keygen_total cap solver dummy))
    (indCPA_le_matrixLoss F _ (Lemma2.hitTest_total F.pke F.keygen_total cap solver dummy))
  exact h.trans (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_left (add_le_add_left tests _) _) _) _) _)

/-- Conditional noise switch. In addition to two realizations, the caller
must link the `P` and `Q` tapes to the actual two solver experiments through
`hreprP` and `hreprQ`. No such link follows from `χP` and `χQ` alone. -/
theorem tight_frodo_cca_eq3_matrix_lwe [NeZero u]
    (P Q : X_noise → ℝ) (a : ℝ) (ha : 1 < a) (s : ℕ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hP : HasSum P 1) (hQ : HasSum Q 1) (hac : ∀ x, Q x = 0 → P x = 0)
    (hm : Summable (fun x => Q x * (P x / Q x) ^ a))
    {χP χQ : PMF (ZMod q)} {encode : Msg → Mat q mb nb}
    (FP : FrodoRealization q n nb mb PK SK C Msg R χP encode)
    (FQ : FrodoRealization q n nb mb PK SK C Msg R χQ encode)
    (cap qG qF qD : ℕ) (dummy : Msg)
    (A : Lemma4Tight.Attack u PK Msg Salt C R K)
    (hg : ∀ pub, Within Lemma4Tight.gCost (A pub) qG)
    (hf : ∀ pub, Within Lemma4Tight.fCost (A pub) qF)
    (hd : ∀ pub, Within Lemma4Tight.dCost (A pub) qD)
    (salts : (u * cap) ^ 2 ≤ Fintype.card Salt)
    (legal : probFailure (runROM (Games.indCCA (Lemma4Tight.uTagged (K := K) FP.pke) u cap A)) = 0)
    (win : (Fin s → X_noise) → ℝ) (hw : ∀ t, 0 ≤ win t) (hw1 : ∀ t, win t ≤ 1)
    (hreprP : searchAdvantage (runROM (Games.owPCA (STU.st (K := K) FP.pke) u cap
      (fun pub => STSecret.withG (Lemma4Tight.tightSolver (K := K) cap dummy A pub)))) =
      ∑' t, Renyi.tapeMass s P t * win t)
    (hreprQ : searchAdvantage (runROM (Games.owPCA (STU.st (K := K) FQ.pke) u cap
      (fun pub => STSecret.withG (Lemma4Tight.tightSolver (K := K) cap dummy A pub)))) =
      ∑' t, Renyi.tapeMass s Q t * win t) :
    let solver := Lemma4Tight.tightSolver (K := K) cap dummy A
    let recovery := baseTestToAdaptive FQ (Lemma2.winTest FQ.pke cap solver dummy)
    let overlap := baseTestToAdaptive FQ (Lemma2.hitTest FQ.pke cap solver dummy)
    indAdvantage (runROM (Games.indCCA (Lemma4Tight.uTagged (K := K) FP.pke) u cap A)) legal ≤
      (((if qF = 0 then 0 else ((qG + qF + u * cap : ℕ) : ℝ) * u * (STSecret.oneKeyFailure FQ.pke FQ.keygen_total).toReal) +
        6 * ((max 1 (qG + qF) : ℕ) : ℝ) / Fintype.card Msg +
        1 / (Fintype.card Salt : ℝ) ^ 2 +
        (cap : ℝ) / Fintype.card Msg +
        (matrixLoss cap χQ encode recovery + matrixLoss cap χQ encode overlap)) *
        Real.exp ((s : ℝ) * Renyi.fullDivergence P Q a)) ^ (1 - 1 / a) +
      (qF : ℝ) / Fintype.card Msg +
      ((u : ℝ) * (cap.choose 2 : ℝ) + (cap : ℝ) * (qD : ℝ)) /
        ((Fintype.card Msg : ℝ) * Fintype.card Salt) +
      ((u * cap : ℕ) : ℝ) * (STSecret.oneKeyFailure FP.pke FP.keygen_total).toReal +
      Lemma4Tight.pkCollision FP.pke u := by
  intro solver recovery overlap
  have h := Theorem1TightEq3.tight_eq3_distribution_switch (K := K) P Q a ha s hp hq hP hQ hac hm
    FP.pke FQ.pke FP.keygen_total FQ.keygen_total cap qG qF qD dummy A hg hf hd salts legal
    win hw hw1 hreprP hreprQ
  have tests := add_le_add
    (indCPA_le_matrixLoss FQ _ (Lemma2.winTest_total FQ.pke FQ.keygen_total cap solver dummy))
    (indCPA_le_matrixLoss FQ _ (Lemma2.hitTest_total FQ.pke FQ.keygen_total cap solver dummy))
  refine h.trans (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_left ?_ _) _) _) _)
  refine Real.rpow_le_rpow ?_ (mul_le_mul_of_nonneg_right (add_le_add_right tests _) (Real.exp_pos _).le) ?_
  · simp only [Games.indAdvantage_eq]
    split_ifs <;> positivity
  · exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans ha)).mpr ha.le)

/-- Same-law uniform-secret reduction at the dimensions of `p`. The realization
and noise law must be supplied separately for each application. -/
theorem tight_frodo_cca_profile_uniform_secret [NeZero u]
    (p : Profile) (t cap qG qF qD : ℕ) [NeZero cap]
    {ψ : PMF (LWEBridge.Z p.d)} {encode : Msg → Mat (2 ^ p.d) 8 8}
    (F : FrodoRealization (2 ^ p.d) p.n 8 8 PK SK C Msg R
      (haveI : NeZero (2 ^ p.d) := ⟨pow_ne_zero p.d (by norm_num)⟩; ψ) encode)
    (dummy : Msg)
    (A : Lemma4Tight.Attack u PK Msg Salt C R K)
    (hg : ∀ pub, Within Lemma4Tight.gCost (A pub) qG)
    (hf : ∀ pub, Within Lemma4Tight.fCost (A pub) qF)
    (hd : ∀ pub, Within Lemma4Tight.dCost (A pub) qD)
    (salts : (u * cap) ^ 2 ≤ Fintype.card Salt)
    (legal : probFailure (runROM (Games.indCCA (Lemma4Tight.uTagged (K := K) F.pke) u cap A)) = 0) :
    let solver := Lemma4Tight.tightSolver (K := K) cap dummy A
    let recovery := baseTestToAdaptive F (Lemma2.winTest F.pke cap solver dummy)
    let overlap := baseTestToAdaptive F (Lemma2.hitTest F.pke cap solver dummy)
    indAdvantage (runROM (Games.indCCA (Lemma4Tight.uTagged (K := K) F.pke) u cap A)) legal ≤
      (uniformSecretLoss p t cap ψ encode recovery + uniformSecretLoss p t cap ψ encode overlap) +
      (6 * ((max 1 (qG + qF) : ℕ) : ℝ) + (qF : ℝ) + (cap : ℝ)) / Fintype.card Msg +
      1 / (Fintype.card Salt : ℝ) ^ 2 +
      ((u : ℝ) * (cap.choose 2 : ℝ) + (cap : ℝ) * (qD : ℝ)) /
        ((Fintype.card Msg : ℝ) * Fintype.card Salt) +
      (((u * cap : ℕ) : ℝ) + (if qF = 0 then 0 else ((qG + qF + u * cap : ℕ) : ℝ) * u)) *
        (STSecret.oneKeyFailure F.pke F.keygen_total).toReal +
      Lemma4Tight.pkCollision F.pke u := by
  intro solver recovery overlap
  have h := Theorem1TightEq3.tight_eq3_same_law (K := K) F.pke F.keygen_total
    cap qG qF qD dummy A hg hf hd salts legal
  have one (B : Lemma2.BaseTest u PK Msg C) (ok : probFailure (Lemma2.experiment F.pke cap B) = 0) :
      indAdvantage (Lemma2.experiment F.pke cap B) ok ≤
        uniformSecretLoss p t cap ψ encode (baseTestToAdaptive F B) := by
    rw [indCPA_eq_realMulti F B ok]
    exact Theorem3MultiUser.adaptive_frodo_uniform_secret (u := u) (c := cap) p t ψ
      (baseTestToAdaptive F B) encode
  have tests := add_le_add
    (one _ (Lemma2.winTest_total F.pke F.keygen_total cap solver dummy))
    (one _ (Lemma2.hitTest_total F.pke F.keygen_total cap solver dummy))
  exact h.trans (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_left (add_le_add_left tests _) _) _) _) _)

end FrodoBridge

end
end Frodo.Security.Theorem1TightFrodo
