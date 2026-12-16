import SecurityProofs.Figure5.KeyTypes
import SecurityProofs.Figure5.ProfilePublic
import SecurityProofs.AppendixC.UTwoKeys
import SecurityProofs.AppendixC.UCCAAverage
import SecurityProofs.AppendixC.SaltCollision
import Batteries.Tactic.OpenPrivate

/-!
Public-key duplication can be bounded by collision of the public matrix
seeds. The map from a uniform master seed to the transmitted matrix seed
uses the supplied primitive. We keep that map explicit.
-/
namespace Frodo.Security.Figure5Matching
open Frodo Frodo.Ietf OracleComp DeferredSampling UCCAAverage Figure5Profile
open SaltCollision
open Finset hiding expect
open Frodo.KEM (Profile)
open private SaltCollision.lower SaltCollision.index_count from SecurityProofs.AppendixC.SaltCollision
open scoped Classical ENNReal
noncomputable section

attribute [local instance] bytesSampler
local instance (p : Profile) : Fintype (Pub p) := finitePub p
local instance (d n : ℕ) : Fintype (Algebraic.Mat d n 8) :=
  inferInstanceAs (Fintype (Fin n → Fin 8 → Fin (2^d)))

private theorem pair_bound {PK SK T : Type} [Fintype PK] [Fintype SK] [DecidableEq T]
    (d : ProbComp (PK × SK)) (ok : probFailure d = 0) (u : ℕ)
    (tag : PK → List Bool) (seed : PK → T)
    (same : ∀ x y, tag x = tag y → seed x = seed y) :
    expect (STEventTrace.keys d u) (fun ps =>
      if Function.Injective (fun i => tag (ps i).1) then (0:ℝ) else 1) ≤
      (u.choose 2 : ℝ) * expect d (fun x => expect d (fun y =>
        if seed x.1 = seed y.1 then (1:ℝ) else 0)) := by
  let hit (p : PairIndex u) (ps : Fin u → PK × SK) : ℝ :=
    if seed (ps (SaltCollision.lower p)).1 = seed (ps p.1).1 then 1 else 0
  have pair (p : PairIndex u) :
      expect (STEventTrace.keys d u) (hit p) =
        expect d (fun x => expect d (fun y => if seed x.1 = seed y.1 then (1:ℝ) else 0)) :=
    UTwoKeys.pair_expect d ok (SaltCollision.lower p) p.1
      (fun eq => (Nat.ne_of_lt p.2.isLt) (congrArg Fin.val eq))
      (fun x y => if seed x.1 = seed y.1 then (1:ℝ) else 0)
  refine le_trans (b := expect (STEventTrace.keys d u) (fun ps => ∑ p, hit p ps)) ?_ ?_
  · apply sum_le_sum
    intro ps _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have hn : ∀ p, 0 ≤ hit p ps := by intro p; unfold hit; split <;> norm_num
    dsimp only
    split
    · exact sum_nonneg fun p _ => hn p
    next bad =>
      have witness (i j : Fin u) (lt : i < j) (eq : tag (ps i).1 = tag (ps j).1) :
          (1 : ℝ) ≤ ∑ p, hit p ps := by
        let p : PairIndex u := ⟨j, ⟨i.val, lt⟩⟩
        apply le_trans _ (single_le_sum (fun a _ => hn a) (mem_univ p))
        exact (ite_eq_left (same _ _ eq)).symm.le
      unfold Function.Injective at bad
      push Not at bad
      obtain ⟨i, j, eq, ne⟩ := bad
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact witness i j lt eq
      · exact witness j i gt eq.symm
  · conv_lhs => unfold expect; simp only [mul_sum]; rw [sum_comm]
    change ∑ p, expect (STEventTrace.keys d u) (hit p) ≤ _
    simp only [pair, sum_const, card_univ, SaltCollision.index_count, nsmul_eq_mul, le_refl]

private theorem bind_expect [Fintype X] [Fintype Y] (d : ProbComp X)
    (k : X → ProbComp Y) (f : Y → ℝ) :
    expect (d >>= k) f = expect d (fun x => expect (k x) f) := by
  simp only [bind_mass, expect, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem ret_expect [Fintype X] (x : X) (f : X → ℝ) :
    expect (pure x) f = f x := by
  simp [expect, probOutput_pure, apply_ite ENNReal.toReal, ite_mul]

private theorem draw_expect [Fintype X] [Nonempty X] (f : X → ℝ) :
    expect (Games.uniform X) f = mean f := by
  simp [expect, Games.uniform, mean, ← mul_sum, div_eq_inv_mul]

private theorem seed_marginal (p : Profile) (pr : Primitives) (f : Bytes 16 → ℝ) :
    expect (pke p pr).keygen (fun x => f x.1.seedA) =
      mean (fun z : Bytes 16 => f ((AlgebraicIetf.ops p pr).matrixSeed z)) := by
  change expect (coins p >>= fun x =>
    pure (Algebraic.pkeKeygen (AlgebraicIetf.ops p pr) ((AlgebraicIetf.ops p pr).matrixSeed x.2) x.1))
    (fun x => f x.1.seedA) = _
  rw [bind_expect]
  simp only [coins, bind_expect, ret_expect, draw_expect]
  exact mean_const (X := Seed p)
    (mean (fun z : Bytes 16 => f ((AlgebraicIetf.ops p pr).matrixSeed z)))

/-- Collision probability of two matrix seeds under the actual primitive. -/
def seedCollision (p : Profile) (pr : Primitives) : ℝ :=
  let g : Bytes 16 → Bytes 16 := (AlgebraicIetf.ops p pr).matrixSeed
  mean fun z => mean fun y => if g z = g y then (1 : ℝ) else 0

open private Figure5Profile.key_total from SecurityProofs.Figure5.ProfilePublic in
theorem duplicate_bound (p : Profile) (pr : Primitives) (u : ℕ) :
    expect (STEventTrace.keys (pke p pr).keygen u) (fun ps =>
      if Function.Injective (fun i => (wire p).pk (ps i).1) then (0 : ℝ) else 1) ≤
      (u.choose 2 : ℝ) * seedCollision p pr := by
  have same (x y : Pub p) (h : (wire p).pk x = (wire p).pk y) :
      (x.seedA : Bytes 16) = y.seedA := congrArg (fun a : Pub p => a.seedA) (Figure5Wire.pk_field_inj p h)
  apply (pair_bound (T := Bytes 16) (pke p pr).keygen (Figure5Profile.key_total p pr) u (wire p).pk
    (fun x => (x.seedA : Bytes 16)) same).trans_eq
  have inner (v : Bytes 16) := seed_marginal p pr (fun y => if v = y then (1:ℝ) else 0)
  apply congrArg (fun a : ℝ => (u.choose 2 : ℝ) * a)
  let g : Bytes 16 → Bytes 16 := (AlgebraicIetf.ops p pr).matrixSeed
  have outer := seed_marginal p pr (fun x => mean fun z : Bytes 16 => if x = g z then 1 else 0)
  refine Eq.trans ?_ outer
  apply congrArg (expect (pke p pr).keygen)
  funext pair
  exact inner pair.1.seedA

private theorem ideal_collision (T : Type) [Fintype T] [Nonempty T] [DecidableEq T] :
    mean (fun g : T → T => mean fun z => mean fun y =>
      if g z = g y then (1:ℝ) else 0) ≤ 2 / (Fintype.card T : ℝ) := by
  let n := (Fintype.card T : ℝ)
  have pair (z y : T) :
      mean (fun g : T → T => if g z = g y then (1:ℝ) else 0) ≤
        (if y = z then (1:ℝ) else 0) + 1 / n := by
    by_cases eq : y = z
    · subst y
      simp only [ite_true, mean_const]
      exact le_add_of_nonneg_right (by unfold n; positivity)
    · have hn : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
      have ht : (0:ℝ) < Fintype.card (T → T) := by exact_mod_cast Fintype.card_pos
      rw [ite_eq_right eq, zero_add]
      apply le_of_eq
      unfold mean n
      rw [sum_boole, div_eq_div_iff ht.ne' hn.ne', one_mul]
      have ec := equal_entries_count T T z y (Ne.symm eq)
      have real := congrArg (fun n : ℕ => (n : ℝ)) ec
      simp only [Nat.cast_mul] at real
      convert real using 1
      congr 4
  rw [mean_comm]
  refine (mean_le _ (fun _ => 2 / n) ?_).trans_eq (mean_const _)
  intro z
  rw [mean_comm]
  apply (mean_le _ _ (pair z)).trans_eq
  rw [mean_add_const]
  have one : mean (fun y => if y = z then (1:ℝ) else 0) = 1 / n := by simp [mean,n]
  rw [one, ← add_div, one_add_one_eq_two]

/-- For a shared ideal 128-bit matrix-seed hash, two independent master
seeds can agree, or their hash outputs can agree at distinct inputs. -/
theorem ideal_seedCollision_bound (p : Profile) (family : (Bytes 16 → Bytes 16) → Primitives)
    (table : ∀ g z, (AlgebraicIetf.ops p (family g)).matrixSeed z = g z) :
    mean (fun g => seedCollision p (family g)) ≤ 2 / (2:ℝ)^128 := by
  have card : Fintype.card (Bytes 16) = 2^(8*16) := by
    rw [← Fintype.card_congr (SeededEncryption.bytesEquiv 16), Fintype.card_fun, Fintype.card_fin]
    simp only [Fintype.card_fin,pow_mul]
    rfl
  have eq (g : Bytes 16 → Bytes 16) :
      ((AlgebraicIetf.ops p (family g)).matrixSeed : Bytes 16 → Bytes 16) = g := funext (table g)
  simp only [seedCollision, eq]
  simpa only [card, Nat.cast_pow, Nat.cast_ofNat] using ideal_collision (Bytes 16)

/-- All users share a single ideal matrix-seed table. The other primitive
operations may be arbitrary functions of that table. -/
theorem ideal_duplicate_bound (p : Profile) (u : ℕ)
    (family : (Bytes 16 → Bytes 16) → Primitives)
    (table : ∀ g z, (AlgebraicIetf.ops p (family g)).matrixSeed z = g z) :
    mean (fun g => expect (STEventTrace.keys (pke p (family g)).keygen u) (fun ps =>
      if Function.Injective (fun i => (wire p).pk (ps i).1) then (0 : ℝ) else 1)) ≤
      (u.choose 2 : ℝ) * (2 / (2 : ℝ)^128) := by
  apply (mean_le _ _ (fun g => duplicate_bound p (family g) u)).trans
  unfold mean
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ideal_seedCollision_bound p family table) (by positivity)

end
end Frodo.Security.Figure5Matching
