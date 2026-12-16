import FO.Sector

/-! # Telescoping the distance cost of replacing selected gates -/

noncomputable section
namespace FO
variable {I T : Type} [Fintype I]

lemma fold_mass (s : List T) (L : T → Vec I → Vec I) (u : Vec I)
    (hL : ∀ t, Iso (L t)) :
    mass (s.foldl (fun x t => L t x) u) = mass u := by
  induction s generalizing u with
  | nil => rfl
  | cons t s ih => exact (ih (L t u)).trans ((hL t).2 u)

lemma hybrid_mag (s : List T) (L R : T → Vec I → Vec I) (active : T → Bool)
    (u : Vec I) (e : ℝ) (hu : mass u = 1)
    (hL : ∀ t, Iso (L t)) (hR : ∀ t, Iso (R t))
    (he : ∀ t, active t = true → ∀ v, mass v = 1 → mag (L t v - R t v) ≤ e)
    (hi : ∀ t, active t = false → L t = R t) :
    mag (s.foldl (fun x t => L t x) u - s.foldl (fun x t => R t x) u) ≤
      (s.countP active : ℝ) * e := by
  induction s using List.reverseRecOn with
  | nil => simp [mag_zero]
  | append_singleton s t ih =>
    let x := s.foldl (fun x t => L t x) u
    let y := s.foldl (fun x t => R t x) u
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_append,
      List.countP_singleton, Nat.cast_add]
    cases ht : active t with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, hi t ht, (hR t).dist]
      exact ih
    | true =>
      simp only [↓reduceIte, Nat.cast_one, add_mul, one_mul]
      have hy : mass y = 1 := (fold_mass s R u hR).trans hu
      refine (mag_triangle (L t x) (L t y) (R t y)).trans
        (add_le_add ?_ (he t ht y hy))
      rw [(hL t).dist]
      exact ih

/-- Only the active entries can change the final probability of the event. -/
theorem hybrid_bound (s : List T) (L R : T → Vec I → Vec I) (active : T → Bool)
    (u : Vec I) (win : I → Prop) (e : ℝ) (hu : mass u = 1)
    (hL : ∀ t, Iso (L t)) (hR : ∀ t, Iso (R t))
    (he : ∀ t, active t = true → ∀ v, mass v = 1 → mag (L t v - R t v) ≤ e)
    (hi : ∀ t, active t = false → L t = R t) :
    |mass (cut win (s.foldl (fun x t => L t x) u)) -
      mass (cut win (s.foldl (fun x t => R t x) u))| ≤ (s.countP active : ℝ) * e :=
  (win_diff ((fold_mass s L u hL).trans hu) ((fold_mass s R u hR).trans hu) win).trans
    (hybrid_mag s L R active u e hu hL hR he hi)

end FO
