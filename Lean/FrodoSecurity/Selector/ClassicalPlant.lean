import Selector.SeedPrefix

/-!
# Classical access to planted key labels

With the public inputs and the other randomness fixed, the baseline
execution identifies a set of key addresses independent of the hidden
injection. Planting changes the output only on a hit in this set.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical
open Finset Seed
noncomputable section

/-- The change in expected selected rate is at most the maximum rate
times the union bound over the addresses of the baseline execution. -/
theorem plant_le {U I V : Type} [Fintype U] [Fintype I] [Nonempty I] {q : ℕ}
    (fit : U ↪ I) (T : I → V) (v : U → V) (a : (I → V) → U → ℝ)
    (valid : ∀ T, IsSelection (a T)) (seen : Finset I) (cap : seen.card ≤ q)
    (stable : ∀ T', (∀ i ∈ seen, T i = T' i) → a T = a T')
    (p : U → ℝ) (m : ℝ) (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m) :
    E (distinct fit) (fun k => select (a (overwrite k T v)) p) ≤
      select (a T) p + m * ((q : ℝ) * Fintype.card U / Fintype.card I) := by
  let hits (k : U → I) := ∑ i ∈ seen, if i ∈ Set.range k then (1 : ℝ) else 0
  have cost : E (distinct fit) hits ≤ (q : ℝ) * Fintype.card U / Fintype.card I := by
    simp only [E, hits, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ seen, (Fintype.card U : ℝ) / Fintype.card I :=
        sum_le_sum fun i _ => SeedPrefix.hit fit i
      _ = (seen.card : ℝ) * (Fintype.card U / (Fintype.card I : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have base : 0 ≤ select (a T) p :=
    sum_nonneg fun i _ => mul_nonneg ((valid T).nonneg i) (hp i).1
  calc
    _ ≤ E (distinct fit) (fun k => select (a T) p + hits k * m) := by
      apply E_mono
      intro k
      have nn (i : I) (_ : i ∈ seen) : 0 ≤ (if i ∈ Set.range k then (1 : ℝ) else 0) :=
        by split <;> norm_num
      by_cases h : ∃ i ∈ seen, i ∈ Set.range k
      · obtain ⟨i, hi, hk⟩ := h
        have one : 1 ≤ hits k := by
          have he := single_le_sum (f := fun j => if j ∈ Set.range k then (1 : ℝ) else 0) nn hi
          rwa [ite_eq_left hk] at he
        exact (select_le (valid _) hm (fun j => (hp j).2)).trans
          ((le_mul_of_one_le_left hm one).trans (le_add_of_nonneg_left base))
      · have eq : a T = a (overwrite k T v) := by
          apply stable
          intro i hi
          have miss : ¬ ∃ j, k j = i := fun hc => h ⟨i, hi, hc⟩
          simp only [overwrite, dite_eq_right miss]
        rw [← eq]
        exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg nn) hm)
    _ ≤ _ := by
      rw [E_add, E_const, E_mul, mul_comm (E _ hits)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cost hm)

end
end GHS25.Selector.ClassicalAccess
