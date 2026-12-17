import Mathlib.Data.Nat.Choose.Cast
import Selector.DuplicateJoint
import Selector.GaussianPrice

/-!
For a fixed matrix generator the encryption table can be ambiguous only
if two different seeds produce the same first block. Count unordered
pairs and use the exact peak of the signed coefficient law. The final
bound averages over a further independent public setup.
-/
namespace Frodo.Security.Gaussian
open Frodo Ietf AdaptiveNoise SampleBudget HonestBytes
open Figure5Expansion Figure5ExpansionAtom Figure5Matching Figure5Profile
open Figure5MixtureSecurity (mean)
open SaltCollision
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open private tuple tuple_map enc_law blocks blocks_atom packE pair
  from SecurityProofs.Correctness.HonestBytes
open private Figure5ExpansionAtom.equal_mass from SecurityProofs.Figure5.ExpansionAtomTable
open private Figure5Expansion.indicator_mean from SecurityProofs.Figure5.IdealExpansionCCA
open private SaltCollision.lower SaltCollision.index_count from SecurityProofs.AppendixC.SaltCollision
open private tie from Selector.GaussianPrice

private theorem peak (r : Spreadness.RingElt .l640) :
    Spreadness.errorLaw .l640 r ≤ 9288 / 65536 := by
  have cap (i : Fin (Spreadness.weights .l640).length) :
      Spreadness.tableLaw .l640 i ≤ 9288 / 65536 := by
    have h : (Spreadness.weights .l640).get i ≤ 9288 := by revert i; decide
    change ((Spreadness.weights .l640).get i : ℝ≥0∞) / 65536 ≤ _
    exact ENNReal.div_le_div_right (by exact_mod_cast h) _
  rw [Spreadness.errorLaw, PMF.map_apply, tsum_fintype]
  by_cases h : ∃ i, r = Spreadness.residue .l640 i
  · obtain ⟨i, rfl⟩ := h
    simpa [Function.Injective.eq_iff (Spreadness.residue_injective .l640)] using cap i
  · simp [not_exists.mp h]

local instance (p : KEM.Profile) : CommRing (R p) := Fin.instCommRing (2 ^ p.d)
section
set_option allowUnsafeReducibility true in
attribute [local reducible] Algebraic.Mat

private theorem ring_peak (p : KEM.Profile) (level : p.level = .l640) (x : R p) :
    ((signedLaw p).map (Int.castRingHom (R p))) x ≤ 9288 / 65536 := by
  obtain ⟨l,v,g⟩ := p
  change l = _ at level
  subst l
  simpa only [← FailureIntegral.noise_cast] using! (peak x)

private theorem residual_peak (p : KEM.Profile) (level : p.level = .l640) (s b : Mat p) :
    ((blocks ((signedLaw p).map (Int.castRingHom (R p))) p.n).map (fun e => s+e)) b ≤
    ((9288:ℝ≥0∞)/65536)^5120 := by
  let ν := (signedLaw p).map (Int.castRingHom (R p))
  have atom : ((blocks ν p.n).map (fun e : Mat p => s+e)) b = blocks ν p.n (b-s) := by
    rw [PMF.map_apply,tsum_eq_single (b-s)]
    · have e : b = s+(b-s) := by funext i j; change b i j = s i j + (b i j - s i j); abel
      exact ite_eq_left e
    · intro x hx
      apply ite_eq_right
      intro e
      apply hx
      funext i j
      have eq : b i j = s i j + x i j := congrFun (congrFun e i) j
      change x i j = b i j - s i j
      rw [eq]; abel
  rw [atom,blocks_atom]
  let β := (9288:ℝ≥0∞)/65536
  have h : ∏ i : Fin 8, ∏ j : Fin p.n, ν ((b-s) i j) ≤ ∏ _i : Fin 8, ∏ _j : Fin p.n, β :=
    Finset.prod_le_prod fun _ _ => Finset.prod_le_prod (fun _ _ => ring_peak p level _)
  refine h.trans_eq ?_
  have ex : p.n * 8 = 5120 := by simp [KEM.Profile.n,level]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,β,← pow_mul,ex]

private theorem fresh_peak (p : KEM.Profile) (level : p.level = .l640) (a : A p) (b : Mat p) :
    ((SeededEncryption.coins _).map (firstBytes p a)) b ≤ ((9288:ℝ≥0∞)/65536)^5120 := by
  let ν := (signedLaw p).map (Int.castRingHom (R p))
  have law : (SeededEncryption.coins _).map (firstBytes p a) =
      (tuple ν p.n .enc).map (first p a) := by
    unfold firstBytes
    rw [show tuple ν p.n .enc = (tuple (signedLaw p) p.n .enc).map (fun e i => (e i : R p)) from (tuple_map (signedLaw p) (Int.castRingHom (R p)) p.n .enc).symm]
    rw [show tuple (signedLaw p) p.n .enc = _ from (ideal_buffer_law p .enc).symm]
    simp only [PMF.map_comp]; rfl
  rw [law,enc_law]
  simp only [pair,PMF.map_bind,PMF.map_comp,Function.comp_def]
  change ((blocks ν p.n).bind fun s => ((blocks ν p.n).bind fun e =>
    (blocks ν 8).map (fun e₂ => first p a (packE (s,e,e₂))))) b ≤ _
  have independent (s e : Mat p) : (blocks ν 8).map (fun e₂ => first p a (packE (s,e,e₂))) = PMF.pure (product p s a+e) := by
    change (blocks ν 8).map (Function.const _ (product p s a+e)) = _
    rw [PMF.map_const]
  simp_rw [independent]
  change ((blocks ν p.n).bind (fun (s : Mat p) => (blocks ν p.n).map (fun (e : Mat p) => product p s a+e))) b ≤ _
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' s, blocks ν p.n s * (((9288:ℝ≥0∞)/65536)^5120) :=
      tsum_le_tsum fun s => mul_le_mul_left' (residual_peak p level (product p s a) b) _
    _ = _ := by rw [ENNReal.tsum_mul_right,(blocks ν p.n).tsum_coe,one_mul]

end

private theorem collision_peak (p : KEM.Profile) (level : p.level = .l640)
    (base : Primitives) (a : Bytes 16) (r t : Seed p) (ne : r ≠ t) :
    (tableLaw p).toOuterMeasure {T | blockAt p base T a r = blockAt p base T a t} ≤
      ((9288:ℝ≥0∞)/65536)^5120 := by
  let c := firstBytes p (AlgebraicIetf.ofWords (Gen p base a))
  let eq := fun (x y : Row p .enc) => decide (c x = c y)
  have event : (tableLaw p).toOuterMeasure {T | blockAt p base T a r = blockAt p base T a t} =
      ((tableLaw p).map (fun T => eq (T .enc r) (T .enc t))) true := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    apply congrArg _; ext T; simp [eq,blockAt,c]
  rw [event,distinct_rows p .enc .enc r t (fun h => ne (congrArg Prod.snd h)) eq,FailureLaw.mix,PMF.bind_apply]
  let rows := SeededEncryption.coins (2*Fintype.card (slots p.n .enc))
  change (∑' x, rows x * (rows.map (eq x)) true) ≤ _
  calc
    _ ≤ ∑' x, rows x * (((9288:ℝ≥0∞)/65536)^5120) := by
      apply tsum_le_tsum; intro x; apply mul_le_mul_left'
      have same := Figure5ExpansionAtom.equal_mass (rows.map c) (c x)
      rw [PMF.map_comp] at same
      exact same.le.trans (fresh_peak p level _ _)
    _ = _ := by rw [ENNReal.tsum_mul_right,rows.tsum_coe,one_mul]

private theorem collision_union {Z X T Y : Type} [Fintype Z] [Fintype X]
    (law : PMF T) (block : T → Z → X → Y)
    (b : ℝ≥0∞) (finite : b ≠ ⊤)
    (bound : ∀ a r t, r ≠ t → law.toOuterMeasure {x | block x a r = block x a t} ≤ b) :
    (law.toOuterMeasure {x | ∃ a r t, r ≠ t ∧ block x a r = block x a t}).toReal ≤
      (Fintype.card Z : ℝ) * ((Fintype.card X).choose 2 : ℝ) * b.toReal := by
  let n := Fintype.card X
  let e : Fin n ≃ X := (Fintype.equivFin _).symm
  let I := Z × PairIndex n
  let F := fun k : I => {x : T |
    block x k.1 (e (SaltCollision.lower k.2)) = block x k.1 (e k.2.1)}
  have cell (k : I) : law.toOuterMeasure (F k) ≤ b := by
    apply bound
    exact e.injective.ne (fun h => (Nat.ne_of_lt k.2.2.isLt) (congrArg Fin.val h))
  have cover : {x | ∃ a r t, r ≠ t ∧ block x a r = block x a t} ⊆ ⋃ k, F k := by
    rintro x ⟨a,r,t,h,eq⟩
    obtain ⟨i,rfl⟩ := e.surjective r
    obtain ⟨j,rfl⟩ := e.surjective t
    apply Set.mem_iUnion.mpr
    rcases lt_or_gt_of_ne (fun hij => h (congrArg e hij) : i ≠ j) with lt | gt
    · exact ⟨⟨a,j,⟨i.val,lt⟩⟩,eq⟩
    · exact ⟨⟨a,i,⟨j.val,gt⟩⟩,eq.symm⟩
  have total : law.toOuterMeasure {x | ∃ a r t, r ≠ t ∧ block x a r = block x a t} ≤
      Fintype.card I * b := by
    refine (MeasureTheory.measure_mono cover).trans ((MeasureTheory.measure_iUnion_le F).trans ?_)
    rw [tsum_fintype]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun k _ => cell k))
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) finite) total).trans_eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,Fintype.card_prod,SaltCollision.index_count,Nat.cast_mul]

private theorem tie_cost (p : KEM.Profile) (seed : 8*p.seedSEBytes = 256) (m : ℕ) :
    (Fintype.card (Bytes 16) : ℝ) * ((Fintype.card (Seed p)).choose 2 : ℝ) *
      (((9288:ℝ≥0∞)/65536)^m).toReal = tie m := by
  unfold tie Seed
  rw [byte_card,byte_card,seed,Nat.cast_choose_two,ENNReal.toReal_pow,ENNReal.toReal_div]
  simp only [Nat.cast_pow,Nat.cast_ofNat, ENNReal.toReal_ofNat]

private theorem peak_finite (m : ℕ) : ((9288:ℝ≥0∞)/65536)^m ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))

/-- Union over all matrix seeds and all *unordered* pairs of
different encryption seeds. No distribution on the generator is needed. -/
theorem cache_bound640 (p : KEM.Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (base : Primitives) :
    ((tableLaw p).toOuterMeasure {T | Bad p base T}).toReal ≤ cacheAmbiguity := by
  have seed : 8*p.seedSEBytes = 256 := by
    simp [KEM.Profile.seedSEBytes, KEM.Profile.secBytes, KEM.Profile.b, level, variant]
  exact (collision_union (tableLaw p) (blockAt p base) _ (peak_finite 5120)
    (collision_peak p level base)).trans_eq (tie_cost p seed 5120)

/-- The same charge covers all keys and messages in the joint experiment. -/
theorem joint_cache_bound640 {W : Type} [Fintype W] [Nonempty W]
    (p : KEM.Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (family : W → SeedMap → Primitives) :
    mean (jointSetup W p) (fun x => @ite ℝ (Bad p (family x.1 x.2.1) x.2.2) (Classical.propDecidable _) 1 0) ≤
      cacheAmbiguity := by
  rw [jointSetup_mean]
  apply le_trans _ (DeferredSampling.mean_const (X := W) _).le
  apply DeferredSampling.mean_le
  intro w
  rw [setup_mean]
  apply le_trans _ (DeferredSampling.mean_const (X := SeedMap) _).le
  apply DeferredSampling.mean_le
  intro g
  refine (Figure5Expansion.indicator_mean (tableLaw p) (Bad p (family w g))).trans_le ?_
  exact cache_bound640 p level variant _

/-- Replacing one implementation by another changes a binary decision
gap by at most twice the cache charge, provided their conditional
acceptance probabilities agree outside the ambiguous-table event. -/
theorem joint_cache_transfer640 {W : Type} [Fintype W] [Nonempty W]
    (p : KEM.Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (family : W → SeedMap → Primitives)
    (f g : Bool → W × Setup p → Set.Icc (0 : ℝ) 1)
    (same : ∀ b x, ¬ Bad p (family x.1 x.2.1) x.2.2 → f b x = g b x) :
    let avg := fun h : Bool → W × Setup p → Set.Icc (0 : ℝ) 1 =>
      fun b => mean (jointSetup W p) (fun x => (h b x : ℝ))
    |avg f true - avg f false| ≤ |avg g true - avg g false| + 2*cacheAmbiguity := by
  intro avg
  let rate := fun x : W × Setup p =>
    @ite ℝ (Bad p (family x.1 x.2.1) x.2.2) (Classical.propDecidable _) 1 0
  have close (h k : Bool → W × Setup p → Set.Icc (0 : ℝ) 1)
      (agree : ∀ b x, ¬ Bad p (family x.1 x.2.1) x.2.2 → h b x = k b x) (b : Bool) :
      avg h b ≤ avg k b + cacheAmbiguity := by
    apply le_trans _ (add_le_add le_rfl (joint_cache_bound640 p level variant family))
    change _ ≤ mean _ (fun x => (k b x : ℝ)) + mean _ rate
    rw [← Figure5MixtureSecurity.mean_add]
    apply Figure5MixtureSecurity.mean_mono
    intro x _
    dsimp only [rate]
    split
    · exact (h b x).property.2.trans (le_add_of_nonneg_left (k b x).property.1)
    next good => rw [agree b x good, add_zero]
  have fg := close f g same
  have gf := close g f (fun b x hx => (same b x hx).symm)
  apply abs_le.mpr
  constructor
  · linarith only [fg false, gf true, neg_le_abs (avg g true - avg g false)]
  · linarith only [fg true, gf false, le_abs_self (avg g true - avg g false)]

end
end Frodo.Security.Gaussian
