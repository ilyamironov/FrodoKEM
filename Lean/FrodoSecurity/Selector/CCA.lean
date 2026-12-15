import Selector.ForkGame
import Selector.OnePass
import SecurityProofs.GHSFrodo.Screened
import SecurityProofs.GHSFrodo.Fresh

/-!
# The selected failure rate in the actual GHS25 reduction

These are selection variants of the fork's Schedule, Screen, Fresh and
Screened arguments. The selected rate depends on the public process,
the default coin and the G-query cap. Good-key screening, public-key
collisions and the average of the absolute per-table biases are retained.
-/
namespace Frodo.Security.GHSFrodo
open QuantumPuncture Rewind GHS5 Figure5MixtureSecurity
open private event_online from SecurityProofs.GHSFrodo.Monitor
open private CPA.height CPA.passes from SecurityProofs.Quantum.GHS5.Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4500
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {PK SK M R C S K Z X : Type} {u c : ℕ}
  [Fintype R] [Nonempty R] [Fintype M] [Nonempty M] [Fintype PK]
  [Fintype S] [Fintype Z] [LinearOrder (PK × M × S)]
  [Fintype SK] [Fintype C] [Fintype K] [Nonempty S] [Nonempty K]
  [NeZero u] [NeZero c] [Nonempty PK] [Nonempty C] [Nonempty Z] [Fintype X]

open private Figure5QuantumCPA.mean_pure from SecurityProofs.Quantum.Figure5.QuantumRecovery
open private cca_convex cca_half screened_average hit_mean collision_mean from SecurityProofs.GHSFrodo.Screen
open private event_cpa from SecurityProofs.GHSFrodo.Monitor
open GHS25.Selector
theorem selection_event (P : X → STU.Base PK SK C M R) (A : X → Adversary u c PK M R C S K Z)
    (g h D : ℕ) (cap : ∀ t, (A t).Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card R) :
    let ps := familySchedule A g h D
    ∀ t,
      (∀ pk, ((Compile.online (P t).enc (A t).screen.toCPA ps).circuit pk).queries = 2*(g+h+D)) ∧
      ∀ (keys : PMF (Keys u PK SK)) (z : R)
      (δ ε : ℝ) (_ : mean keys (selectedRate (P t) z (A t) g) ≤ δ) (_ : 0 ≤ ε) (_ : ε ≤ 1)
      (_ : SpreadOn (P t) keys ε) (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2),
      cca (P t) keys z (A t) false ≤
        eventCost (P t).enc (keys.map pub) (A t).screen.toCPA ps (g+h+D) L pos +
        failurePrice g D δ ε (tau u c S) + jointPrice ε g D (tau u c S) + collision keys / 2 := by
  let B := fun t => (A t).screen.toCPA
  let ht := fun x : X × (Fin u → PK) => CPA.height ((B x.1).plan x.2)
  let k := Finset.univ.sup ht
  let ps := CPA.schedule k (g+(h+D))
  dsimp only
  intro t
  have room (pk : Fin u → PK) : CPA.height ((B t).plan pk) ≤ k :=
    Finset.le_sup (f := ht) (Finset.mem_univ (t,pk))
  have cb := (A t).screen.toCPA_bounded g h D ((A t).screen_bounded (cap t))
  have fits (pk : Fin u → PK) : CPA.Fits ps ((B t).plan pk) :=
    CPA.passes pk k ((B t).plan pk) [] Finset.univ g (h+D) D k (cb pk) (room pk) le_rfl
  have counts (pk : Slot u c → PK) := Compile.online_counts (P t).enc (B t) ps pk
  simp only [show ps.count .oracle = g+h+D by simp only [ps, CPA.schedule_count, Nat.add_assoc]] at counts
  refine ⟨fun pk => (counts pk).1,?_⟩
  intro keys z δ ε avg lo hi spread L pos size
  have same := advantage_eq (B t) (Compile.online (P t).enc (B t) ps) keys z
    (fun pk => Compile.online_trial (P t).enc (B t) g (h+D) D cb ps pk (fits pk) z)
  have bound : cpa (P t).enc keys z (B t) ≤
      eventCost (P t).enc (keys.map pub) (B t) ps (g+h+D) L pos := by
    rw [same]
    exact event_online (Compile.online (P t).enc (B t) ps) (keys.map pub) z
      (g+h+D) (2*(g+h+D)) L pos (by omega)
      (fun pk => (counts pk).1.le) (fun pk => (counts pk).2.le) fit large
  exact (theorem5_selection_user (P t) keys z (A t) g h D (cap t) δ ε avg lo hi spread).trans
    (add_le_add (add_le_add (add_le_add bound le_rfl) le_rfl) le_rfl)

theorem screened_selection_event (P : X → STU.Base PK SK C M R)
    (A : X → Adversary u c PK M R C S K Z)
    (g h D : ℕ) (cap : ∀ t, (A t).Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card R) :
    let ps := familySchedule A g h D
    ∀ t,
      (∀ pk, ((Compile.online (P t).enc (A t).screen.toCPA ps).circuit pk).queries = 2*(g+h+D)) ∧
      ∀ (keys : PMF (Keys u PK SK)) (z : R) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1)
      (good : Keys u PK SK → Prop)
      (_ : ∀ ks, keys ks ≠ 0 → good ks → ∀ i, Spread (P t) (pub ks i) ε)
      (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2) (amp : Bool),
      let E := Compile.online (P t).enc (A t).screen.toCPA ps
      cca (P t) keys z (A t) false ≤
        Online.Adversary.overhead (Slot u c) M S R (g+h+D) +
        coefficient (2*(g+h+D)) amp * Hybrid.win (Public.branch (Public.slotKeys c (keys.map pub))
          (P t).enc (E.reduction E.serial (method L pos amp)) true) +
        mean keys (fun ks => failurePrice g D (selectedRate (P t) z (A t) g ks) ε (tau u c S)) +
        jointPrice ε g D (tau u c S) + collision keys / 2 +
        mean keys (fun ks => if good ks then 0 else 1) / 2 := by
  intro ps
  have H := selection_event P A g h D cap fit large
  refine fun t => ⟨(H t).1, ?_⟩
  intro keys z ε lo hi good hp L pos size amp E
  apply (cca_convex _ _ _ _).trans
  rw [← hit_mean, ← collision_mean]
  apply screened_average
  intro ks positive
  by_cases ok : good ks
  · rw [ite_eq_left ok, zero_div, add_zero]
    have spread : SpreadOn (P t) (PMF.pure ks) ε := by
      intro v hv
      have e : v = ks := by
        by_contra hne
        exact hv (by simp [PMF.pure_apply,hne])
      subst v
      exact hp ks positive ok
    have bound := (H t).2 (PMF.pure ks) z (selectedRate (P t) z (A t) g ks) ε
      (by rw [Figure5QuantumCPA.mean_pure]) lo hi spread L pos size
    have ev := event_le (P t).enc ((PMF.pure ks).map pub) (A t).screen.toCPA ps (g+h+D) L pos amp
    exact bound.trans (add_le_add (add_le_add (add_le_add ev le_rfl) le_rfl) le_rfl)
  · rw [ite_eq_right ok]
    apply (cca_half _ _ _ _).trans
    apply le_add_of_nonneg_left
    have co : 0 ≤ coefficient (2*(g+h+D)) amp := by unfold coefficient; split <;> positivity
    have col : 0 ≤ collision (PMF.pure ks) := by
      rw [collision, Figure5QuantumCPA.mean_pure]
      split <;> norm_num
    have ov : 0 ≤ Online.Adversary.overhead (Slot u c) M S R (g+h+D) := by
      unfold Online.Adversary.overhead
      dsimp only
      positivity
    have jo : 0 ≤ jointPrice ε g D (tau u c S) := by
      rw [jointPrice_eq]
      unfold tau
      positivity
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg ov
      (mul_nonneg co ENNReal.toReal_nonneg)) (sq_nonneg _)) jo) (by positivity)

theorem event_selected_user_counted (P : STU.Base PK SK C M R) (A : Adversary u c PK M R C S K Z)
    (g h d : ℕ) (cap : A.Bounded g h d)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card R) :
    ∃ ps : List CPA.Phase,
      (∀ pk, ((Compile.online P.enc A.screen.toCPA ps).circuit pk).queries = 2*(g+h+d)) ∧
      ∀ (keys : PMF (Keys u PK SK)) (z : R)
      (δ ε : ℝ) (_ : mean keys (selectedRate P z A g) ≤ δ) (_ : 0 ≤ ε) (_ : ε ≤ 1) (_ : SpreadOn P keys ε)
      (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+d) ≤ L^2),
      cca P keys z A false ≤ eventCost P.enc (keys.map pub) A.screen.toCPA ps (g+h+d) L pos +
        failurePrice g d δ ε (tau u c S) + jointPrice ε g d (tau u c S) + collision keys / 2 := by
  obtain ⟨ps,counts,result⟩ := event_cpa (SK:=SK) P.enc A.screen.toCPA g (h+d) d
    (A.screen.toCPA_bounded g h d (A.screen_bounded cap)) fit large
  rw [← Nat.add_assoc] at counts
  refine ⟨ps,counts,?_⟩
  intro keys z δ ε avg lo hi spread L pos size
  have bound := result keys z L pos (by omega)
  rw [← Nat.add_assoc] at bound
  exact (theorem5_selection_user P keys z A g h d cap δ ε avg lo hi spread).trans
    (add_le_add (add_le_add (add_le_add bound le_rfl) le_rfl) le_rfl)

end

open Frodo.Algebraic PKE QuantumPuncture.Rewind GHS5
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8000
set_option linter.unusedSectionVars false

variable {d n u c : ℕ} [NeZero u] [NeZero c] {W M R S K Z : Type}
  [Fintype W] [Nonempty W] [Fintype M] [Nonempty M] [Fintype R] [Nonempty R]
  [Fintype S] [Nonempty S] [Fintype K] [Nonempty K] [Fintype Z] [Nonempty Z]
  [LinearOrder (Design d n × M × S)]

theorem fresh_selected_cca_to_lwe (sample : W → Residue d)
    (encode : M → Mat d 8 8) (decode : Mat d 8 8 → M)
    (A : GHS5.Adversary u c (Design d n) M (Coins W n) (Body d n) S K Z)
    (g h D : ℕ) (cap : A.Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card (Coins W n)) :
    let P := scheme n sample encode decode
    let keys := setup sample n u
    ∃ ps : List CPA.Phase, ∀ (z : Coins W n) (δ ε : ℝ)
      (_ : Figure5MixtureSecurity.mean keys (selectedRate P z A g) ≤ δ) (_ : 0 ≤ ε)
      (_ : ε ≤ 1) (_ : SpreadOn P keys ε) (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2),
      cca P keys z A false ≤ freshPrice sample encode A.screen.toCPA ps (g+h+D) L pos +
        failurePrice g D δ ε (tau u c S) + jointPrice ε g D (tau u c S) + collision keys / 2 := by
  intro P keys
  obtain ⟨ps,count,result⟩ := event_selected_user_counted P A g h D cap fit large
  refine ⟨ps,?_⟩
  intro z δ ε avg lo hi spread L pos size
  exact (result keys z δ ε avg lo hi spread L pos size).trans
    (add_le_add (add_le_add (add_le_add
      (fresh_event sample encode A.screen.toCPA ps (g+h+D) L pos count)
      le_rfl) le_rfl) le_rfl)

end

open Frodo.Algebraic PKE QuantumPuncture.Rewind GHS5
open DeferredSampling (mean)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
set_option pp.maxSteps 450

variable {d n u c : ℕ} [NeZero u] [NeZero c] {W I M R S K Z : Type}
  [Fintype W] [Nonempty W] [Fintype I] [Nonempty I] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  [Fintype Z] [Nonempty Z] [LinearOrder (Design d n × M × S)]

/-- The budget b covers one complete monitor. It is independent of the
query budget used to establish the mean selected failure rate. -/
theorem seeded_selected_cca_to_lwe (sample : W → Residue d)
    (encode : M → Mat d 8 8) (decode : Mat d 8 8 → M)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) M R (Body d n) S K Z)
    (g h D : ℕ) (cap : ∀ T, (A T).Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card R)
    (p : ℝ) (bound : ∀ x, (((PMF.uniformOfFintype W).map sample) x).toReal ≤ p)
    (z : R) (δ : ℝ) (avg : mean (fun T : Table W I R n =>
      Figure5MixtureSecurity.mean (shortKeys sample T u)
        (selectedRate (shortScheme sample encode decode T) z (A T) g)) ≤ δ) :
    let P := fun T : Table W I R n => shortScheme sample encode decode T
    let keys := fun T : Table W I R n => shortKeys sample T u
    let ε : ℝ := 1 / Fintype.card R
    let ps := familySchedule A g h D
      let E := fun T => Compile.online (P T).enc (A T).screen.toCPA ps
      ∀ (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2)
      (b : ℕ) (_ : onePass (fun T => (P T).enc) E b) (amp : Bool),
      mean (fun T => cca (P T) (keys T) z (A T) false) ≤
        seedPrice sample encode (fun T => (P T).enc) E (g+h+D) L pos amp b +
        failurePrice g D δ ε (tau u c S) + jointPrice ε g D (tau u c S) +
        ((u.choose 2 : ℝ) / Fintype.card (Mat d n n)) / 2 +
        (u * ((Fintype.card R).choose 2 : ℝ) * p^(8*(n+8))) / 2 := by
  intro P keys ε
  have all := screened_selection_event P A g h D cap fit large
  intro ps E L pos size b access amp
  let m := method L pos amp
  let enc := fun T => (P T).enc
  have det := seed_detect sample encode enc E m (2*(g+h+D))
    (fun T pk => ((all T).1 pk).le) (Reprogram.budget 0 b m) (onePass.mixed enc E b access m)
  have lo : 0 ≤ ε := by unfold ε; positivity
  have hi : ε ≤ 1 := by
    apply div_le_self (by norm_num)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have fail := integrated_failure keys (fun T => selectedRate (P T) z (A T) g) g D ε (tau u c S) δ
    (fun T => selectedRate_nonneg (P T) z (A T) g) avg
  have bad := badKeys_mean (I:=I) (R:=R) (n:=n) sample u p bound
  have event (T : Table W I R n) := (all T).2 (keys T) z ε lo hi
    (fun ks => ∀ i, goodKey sample T (pub ks i))
    (fun ks _ hgood i => goodKey_spread sample encode decode T (pub ks i) (hgood i))
    L pos size amp
  exact integrate_screen _ _ _ _ _ _ _ _ _ _ _ _ amp event det fail
    (fun T => shortKeys_collision sample T u) (by
      refine le_trans (le_of_eq ?_) bad
      apply congrArg (mean (X:=Table W I R n))
      funext T
      apply congrArg (Figure5MixtureSecurity.mean (keys T))
      funext ks
      by_cases h : ∀ i, goodKey sample T (pub ks i)
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h])

end
end Frodo.Security.GHSFrodo
