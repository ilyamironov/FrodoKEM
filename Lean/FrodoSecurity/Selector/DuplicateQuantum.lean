import Selector.DuplicateKeys
import SecurityProofs.Quantum.Figure5.MeasuredDigestCollision

/-! The duplicate-key bound for the quantum Figure 5 source uses its
actual joint key-coin tape. The fixed matrix generator may be arbitrary. -/
namespace Frodo.Security.Figure5MeasuredMulti
open Frodo Figure5Profile Figure5QuantumCPA Figure5MixtureSecurity Figure5Expansion
open Figure5KeyAtom Figure5ProspectiveCollision
open SaltCollision (PairIndex)
open SHAKEMatrix (flat)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 600000
open private SaltCollision.lower SaltCollision.index_count from SecurityProofs.AppendixC.SaltCollision
open private Figure5Matching.one_pair from Selector.DuplicateKeys
open private generation from SecurityProofs.Quantum.Figure5.MeasuredDigestCollision

private theorem count_pairs {X Y : Type} [DecidableEq Y] {u : ℕ}
    (f : Fin u → X) (g : Fin u → Y) (project : ∀ i j, f i = f j → g i = g j) :
    Figure5ProspectiveCollision.bad f ≤
      ∑ a : PairIndex u, if g (SaltCollision.lower a) = g a.1 then (1:ℝ) else 0 := by
  let hit (a : PairIndex u) : ℝ := if g (SaltCollision.lower a) = g a.1 then 1 else 0
  have nn (a : PairIndex u) : 0 ≤ hit a := by unfold hit; split <;> norm_num
  unfold Figure5ProspectiveCollision.bad
  split
  · exact Finset.sum_nonneg fun a _ => nn a
  next notInj =>
    have witness (i j : Fin u) (hlt : i < j) (eq : f i = f j) : 1 ≤ ∑ a, hit a := by
      let a : PairIndex u := ⟨j,⟨i.val,hlt⟩⟩
      apply le_trans _ (Finset.single_le_sum (fun b _ => nn b) (Finset.mem_univ a))
      exact (ite_eq_left (project i j eq)).symm.le
    unfold Function.Injective at notInj
    push Not at notInj
    obtain ⟨i,j,eq,ne⟩ := notInj
    rcases lt_or_gt_of_ne ne with h | h
    · exact witness i j h eq
    · exact witness j i h eq.symm

/-- A repeated master seed or matrix seed alone causes no charge.
Only users (and not challenge slots) enter the pair count. -/
theorem duplicateKeyMass_le (p : Profile) (base : Ietf.Primitives) (u : ℕ) :
    duplicateKeyMass p base u ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) := by
  let μ := flat (Fin u → KeyCoins p)
  let γ : ℝ := 1 / 2^Spreadness.gamma (SamplerLaw.level p)
  let pks := fun (x : Fin u → KeyCoins p) (T : Table p) => (generation u (primitives p base T) x).pubs
  let mat := fun (x : Fin u → KeyCoins p) (T : Table p) (i : Fin u) =>
    blockAtKey p base T (x i).1 (x i).2.1
  let cost := fun (x : Fin u → KeyCoins p) (a : PairIndex u) =>
    (if (x (SaltCollision.lower a)).1 = (x a.1).1 then (1:ℝ) else 0) + γ
  have localBound (x : Fin u → KeyCoins p) :
      mean (tableLaw p) (fun T => Figure5ProspectiveCollision.bad (pks x T)) ≤ ∑ a, cost x a := by
    have project (T : Table p) (i j : Fin u) (e : pks x T i = pks x T j) : mat x T i = mat x T j := by
      have eq (k : Fin u) : view p (pks x T k) = mat x T k := view_actual p base T (x k).1 (x k).2.1
      exact (eq i).symm.trans ((congrArg (view p) e).trans (eq j))
    apply (mean_mono (tableLaw p) (fun T _ => count_pairs (pks x T) (mat x T) (project T))).trans
    rw [mean_fintype_sum]
    apply Finset.sum_le_sum; intro a _
    exact Figure5Matching.one_pair p base _ _ _ _
  have price (a : PairIndex u) : mean μ (fun x => cost x a) = seedMass p + γ := by
    let i := SaltCollision.lower a
    have ne : i ≠ a.1 := fun eq => (Nat.ne_of_lt a.2.isLt) (congrArg Fin.val eq)
    let hit := fun t : Fin u → Seed p => if t i = t a.1 then (1:ℝ) else 0
    have eq : mean μ (fun x => hit (fun j => (x j).1)) = mean (flat (Fin u → Seed p)) hit :=
      uniform_projection (I:=Fin u) (Equiv.refl (KeyCoins p)) hit
    change mean μ (fun x => hit (fun j => (x j).1) + γ) = _
    rw [mean_add,const_mean,eq]
    unfold hit
    congr 1
    refine Eq.trans ?_ ((uniform_pair (X := Seed p) i a.1 ne).trans ?_)
    · congr 2 <;> try exact Subsingleton.elim _ _
      funext t
      congr 1
    · simp [seedMass,Seed,Figure5ExpansionAtom.byte_card]
  apply (mean_mono μ (fun x _ => localBound x)).trans_eq
  rw [mean_fintype_sum]
  simp only [price,Finset.sum_const,Finset.card_univ,SaltCollision.index_count,nsmul_eq_mul,γ]

private theorem round_pair {r : ℝ} {u g k : ℕ} (hu : u = 2^32) (h : k+32 ≤ g)
    (b : r ≤ (u.choose 2 : ℝ) * (1/2^k + 1/2^g)) :
    r < 2^63/2^k := by
  have small : (1:ℝ)/2^g ≤ 1/2^(k+32) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have bound := mul_le_mul_of_nonneg_left (add_le_add_right small ((1:ℝ)/2^k))
    (Nat.cast_nonneg (α:=ℝ) (u.choose 2))
  refine b.trans_lt (bound.trans_lt ?_)
  rw [pow_add, mul_comm ((2:ℝ)^k), ← div_div, ← add_div, ← mul_div_assoc]
  exact div_lt_div_of_pos_right (by rw [hu, Nat.choose_two_right]; norm_num) (by positivity)

/-- At 2³² users the exact pair count saves a bit. The standard
profiles give strict bounds 2⁻¹⁹³, 2⁻³²¹ and 2⁻⁴⁴⁹ respectively. -/
theorem duplicateKeyMass_32_lt (p : Profile) (base : Ietf.Primitives) (u : ℕ) (hu : u = 2^32) :
    duplicateKeyMass p base u < 2^63 / 2^(8*p.seedSEBytes) := by
  have h : 8*p.seedSEBytes + 32 ≤ Spreadness.gamma (SamplerLaw.level p) := by
    rcases p with ⟨l,v,g⟩
    cases l <;> cases v <;> cases g <;> decide
  have b := duplicateKeyMass_le p base u
  rw [seedMass] at b
  generalize duplicateKeyMass p base u = κ at b ⊢
  exact round_pair hu h b

theorem duplicateKeyMass_32_le (p : Profile) (base : Ietf.Primitives) (u : ℕ) (hu : u = 2^32) :
    duplicateKeyMass p base u ≤ 2^63 / 2^(8*p.seedSEBytes) :=
  (duplicateKeyMass_32_lt p base u hu).le

set_option exponentiation.threshold 1024 in
/-- In the standard 1344 profile the pair term fits inside one fifth of
the 2⁻²⁴ additive budget. -/
theorem duplicateKeyMass_1344_le {p : Profile} (lev : p.level = .l1344)
    (std : p.variant = .standard) (base : Ietf.Primitives) (u : ℕ) (hu : u = 2^32) :
    duplicateKeyMass p base u ≤ 1/5/2^24 := by
  have se : 8*p.seedSEBytes = 512 := by
    simp [KEM.Profile.seedSEBytes,std,KEM.Profile.secBytes,KEM.Profile.b,lev]
  have upper : 2^63 / (2:ℝ)^(8*p.seedSEBytes) ≤ 1/5/2^24 := by rw [se]; norm_num
  exact le_trans (duplicateKeyMass_32_le p base u hu) upper

end
end Frodo.Security.Figure5MeasuredMulti
