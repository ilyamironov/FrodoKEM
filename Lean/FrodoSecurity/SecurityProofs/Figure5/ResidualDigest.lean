import SecurityProofs.Figure5.MatchingTables
import SecurityProofs.Shared.DeferredSampling
import SecurityProofs.AppendixC.SaltCollision
import Batteries.Tactic.OpenPrivate

/-! Account separately for duplicate public-key encodings and collisions
between digest values at distinct public-key encodings. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling Finset SaltCollision
open private SaltCollision.lower SaltCollision.index_count from SecurityProofs.AppendixC.SaltCollision
open scoped Classical
noncomputable section

variable {u : ℕ} {D : Type} [Fintype D] [Nonempty D]

/-- The digest table may include arbitrary additional cells. Only the public
keys need to be covered, and the result is uniform in the outside completion. -/
theorem digest_bound (f : Fin u → Bits) (b : Finset Bits) (cover : ∀ i, f i ∈ b)
    (out : Bits → D) :
    mean (fun d : b → D =>
      if Function.Injective (fun i => extend b out d (f i)) then (0 : ℝ) else 1) ≤
      (if Function.Injective f then (0 : ℝ) else 1) + (u.choose 2 : ℝ) / Fintype.card D := by
  by_cases inj : Function.Injective f
  · rw [ite_eq_left inj, zero_add]
    let x : Fin u → b := fun i => ⟨f i, cover i⟩
    let hit (p : PairIndex u) (d : b → D) : ℝ :=
      if d (x (SaltCollision.lower p)) = d (x p.1) then 1 else 0
    have pair (p : PairIndex u) : mean (hit p) = 1 / Fintype.card D := by
      have hd : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
      have ht : (0 : ℝ) < Fintype.card (b → D) := by exact_mod_cast Fintype.card_pos
      have ne : x (SaltCollision.lower p) ≠ x p.1 := fun eq =>
        (Nat.ne_of_lt p.2.isLt) (congrArg Fin.val (inj (congrArg Subtype.val eq)))
      unfold mean hit
      rw [sum_boole, div_eq_div_iff ht.ne' hd.ne', one_mul]
      exact_mod_cast equal_entries_count b D _ _ ne
    refine le_trans (b := mean fun d : b → D => ∑ p, hit p d) (mean_le _ _ ?_) ?_
    · intro d
      have hn : ∀ p, 0 ≤ hit p d := by intro p; unfold hit; split <;> norm_num
      split
      · exact sum_nonneg fun p _ => hn p
      next bad =>
        have witness (i j : Fin u) (lt : i < j) (eq : extend b out d (f i) = extend b out d (f j)) :
            (1 : ℝ) ≤ ∑ p, hit p d := by
          let p : PairIndex u := ⟨j, ⟨i.val, lt⟩⟩
          apply le_trans _ (single_le_sum (fun a _ => hn a) (mem_univ p))
          have he : d (x (SaltCollision.lower p)) = d (x p.1) := by
            simpa [extend, cover, x, p, SaltCollision.lower] using eq
          exact (ite_eq_left he).symm.le
        unfold Function.Injective at bad
        push Not at bad
        obtain ⟨i, j, eq, ne⟩ := bad
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact witness i j lt eq
        · exact witness j i gt eq.symm
    · unfold mean
      rw [sum_comm, sum_div]
      change ∑ p, mean (hit p) ≤ _
      simp only [pair, sum_const, card_univ, SaltCollision.index_count, nsmul_eq_mul, mul_one_div, le_refl]
  · rw [ite_eq_right inj]
    refine le_trans (b := mean fun _ : b → D => (1 : ℝ)) (mean_le _ _ ?_) ?_
    · intro d; split <;> norm_num
    · rw [mean_const]
      exact le_add_of_nonneg_right (by positivity)

end
end Frodo.Security.Figure5Matching
