import Selector.Single

/-!
# Lifting a scalar sampler law to the two tagged raw cells

A cell stores key words and encryption words. The functions below consume
only the half selected by the corresponding tag. Reshaping a uniformly
sampled word array and applying the coefficient sampler produces exactly
the product laws of the Fourier proof.
-/

open Frodo.Algebraic Frodo.Security Frodo.Security.GHSFrodo
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo
open Law Finset

section Laws
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def Push (μ : Law α) (ν : Law β) (f : α → β) : Prop :=
  ∀ g : β → ℝ, μ.avg (fun x => g (f x)) = ν.avg g

private theorem of_mass [DecidableEq β] {μ : Law α} {ν : Law β} {f : α → β}
    (h : ∀ b, μ.avg (fun a => if f a = b then 1 else 0) = ν.mass b) : Push μ ν f := by
  intro g
  unfold avg
  simp_rw [← h]
  simp only [avg, sum_mul]
  rw [sum_comm (γ := β)]
  apply sum_congr rfl
  intro a _
  simp [mul_ite, ite_mul]

theorem Push.mass [DecidableEq β] {μ : Law α} {ν : Law β} {f : α → β}
    (h : Push μ ν f) (b : β) :
    μ.avg (fun a => if f a = b then 1 else 0) = ν.mass b := by
  rw [h (fun x => if x = b then 1 else 0)]
  simp [avg, mul_ite]

theorem Push.array [DecidableEq ι] {μ : Law α} {ν : Law β} {f : α → β}
    (h : Push μ ν f) : Push (μ.iid ι) (ν.iid ι) (fun v => fun i => f (v i)) := by
  apply of_mass
  intro b
  change (∑ v : ι → α, (∏ i, μ.mass (v i)) *
      (if (fun i => f (v i)) = b then 1 else 0)) = ∏ i, ν.mass (b i)
  simp_rw [← h.mass]
  unfold avg
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib]
  by_cases hv : (fun i => f (v i)) = b
  · subst b
    simp
  · rw [ite_eq_right hv]
    have hc : ∃ i, f (v i) ≠ b i := by simpa [funext_iff] using hv
    obtain ⟨i, hi⟩ := hc
    rw [prod_eq_zero (f := fun j => if f (v j) = b j then (1:ℝ) else 0) (mem_univ i) (show (if f (v i) = b i then (1:ℝ) else 0) = 0
      from ite_eq_right hi)]

variable [Nonempty α] [Nonempty β]

private theorem uniform_array (α ι : Type) [Fintype α] [Fintype ι] [Nonempty α]
    [DecidableEq ι] : (uniform α).iid ι = uniform (ι → α) := by
  have hh : ((uniform α).iid ι).mass = (uniform (ι → α)).mass := by
    funext v
    simp only [Law.iid, Law.uniform, prod_const, card_univ, Fintype.card_fun,
      Nat.cast_pow, one_div_pow]
  cases ha : (uniform α).iid ι
  cases hb : uniform (ι → α)
  rw [ha,hb] at hh
  simp only at hh
  congr

private theorem uniform_prod (g : α → β → ℝ) :
    (uniform (α × β)).avg (fun v => g v.1 v.2) =
       (uniform α).avg (fun x => (uniform β).avg fun y => g x y) := by
  simp only [Law.avg, Law.uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    one_div, mul_inv_rev, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private theorem uniform_equiv (e : α ≃ β) : Push (uniform α) (uniform β) e := by
  intro g
  simp only [Law.avg, Law.uniform, Fintype.card_congr e]
  exact e.sum_comp (fun b => 1 / (Fintype.card β : ℝ) * g b)

end Laws

variable {D n : ℕ} {W : Type} [Fintype W] [Nonempty W]
    {sample : W → Residue D} {χ : Law (Residue D)}

private theorem sample_vec (n : ℕ)
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x) :
    Push (uniform (Fin n → W)) (χ.iid (Fin n)) (fun y => sample ∘ y) := by
  rw [← uniform_array]
  exact (of_mass hw).array

private theorem sample_col (n : ℕ)
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hs : ∀ x, χ.mass (-x) = χ.mass x) :
    Push (uniform ((Fin n → W) × (Fin n → W))) (χ.iid (Fin (n+n)))
      (fun v => signedPair D n (sample ∘ v.1, sample ∘ v.2)) := by
  intro g
  rw [uniform_prod (fun s e => g (signedPair D n (sample ∘ s, sample ∘ e))),
    signed_sample χ hs, ← sample_vec n hw
      (fun s => (χ.iid (Fin n)).avg (fun e => g (signedPair D n (s,e))))]
  apply congrArg (avg (uniform (Fin n → W)))
  funext s
  exact sample_vec n hw (fun e => g (signedPair D n (sample ∘ s,e)))

theorem key_law (n : ℕ)
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hs : ∀ x, χ.mass (-x) = χ.mass x) :
    Push (uniform (Cell W n)) ((χ.iid (Fin (n+n))).iid (Fin 8)) (keyTapes sample) := by
  intro g
  unfold keyTapes
  rw [uniform_prod (fun (k : KeyCoins W n) (_ : Coins W n) => g (fun j => signedPair D n (sample ∘ (k j).1, sample ∘ (k j).2)))]
  simp only [avg_const]
  rw [← uniform_array]
  exact (sample_col n hw hs).array g

/-- One uniformly sampled raw key cell gives the product of all eight
independent signed key-column distributions. -/
theorem key_rows {n : ℕ}
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hs : ∀ x, χ.mass (-x) = χ.mass x) (row : Batch (Residue D) n) :
    (uniform (Cell W n)).avg (fun v => if keyTapes sample v = row then 1 else 0) =
      ∏ c, (χ.iid (Fin (n+n))).mass (row c) :=
  (key_law n hw hs).mass row

private def reshape (W : Type) (n : ℕ) : Coins W n ≃ (Batch W n × Block W) where
  toFun w := (fun i => Fin.addCases (w i).1 (w i).2.1, fun i => (w i).2.2)
  invFun z := fun i => (z.1 i ∘ Fin.castAdd n, z.1 i ∘ Fin.natAdd n, z.2 i)
  left_inv w := by
    funext i
    apply Prod.ext
    · funext j
      simp only [Function.comp_apply, Fin.addCases_left]
    · apply Prod.ext
      · funext j
        simp only [Function.comp_apply, Fin.addCases_right]
      · rfl
  right_inv z := by
    apply Prod.ext
    · funext i j
      refine Fin.addCases ?_ ?_ j
      · intro a
        simp only [Fin.addCases_left, Function.comp_apply]
      · intro a
        simp only [Fin.addCases_right, Function.comp_apply]
    · rfl

private theorem sample_mat (n : ℕ)
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x) :
    Push (uniform (Fin 8 → Fin n → W)) ((χ.iid (Fin n)).iid (Fin 8))
      (fun w => fun i => sample ∘ w i) := by
  rw [← uniform_array]
  exact (sample_vec n hw).array

theorem enc_law
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (g : Batch (Residue D) n → Block (Residue D) → ℝ) :
    (uniform (Cell W n)).avg (fun w => g (encTapes sample w) (encLast sample w)) =
      ((χ.iid (Fin (n+n))).iid (Fin 8)).avg (fun y =>
        ((χ.iid (Fin 8)).iid (Fin 8)).avg fun z => g y z) := by
  let F (w : Batch W n) (z : Block W) :=
    g (fun i => sample ∘ w i) (fun i => sample ∘ z i)
  let f (r : Batch W n × Block W) := F r.1 r.2
  have he (w : Cell W n) : g (encTapes sample w) (encLast sample w) =
      f (reshape W n w.2) := by
    have hg : encTapes sample w = (fun i => sample ∘ (reshape W n w.2).1 i) := by
      funext i j
      refine Fin.addCases ?_ ?_ j
      · intro a
        simp only [encTapes, reshape, Equiv.coe_fn_mk, Function.comp_apply, Fin.addCases_left]
      · intro a
        simp only [encTapes, reshape, Equiv.coe_fn_mk, Function.comp_apply, Fin.addCases_right]
    rw [hg]
    rfl
  simp_rw [he]
  rw [uniform_prod (fun (_ : KeyCoins W n) c => f (reshape W n c)),
    avg_const, uniform_equiv (reshape W n) f]
  change (uniform (Batch W n × Block W)).avg (fun x => F x.1 x.2) = _
  rw [uniform_prod F, ← sample_mat (n+n) hw
    (fun y => ((χ.iid (Fin 8)).iid (Fin 8)).avg fun z => g y z)]
  apply congrArg (avg (uniform (Batch W n)))
  funext y
  exact sample_mat 8 hw (g (fun i => sample ∘ y i))

/-- The conditional fresh rate in the shared-table transfer is exactly
the probability used by the one-column public test. -/
theorem raw_fresh (B : ℕ)
    (hw : ∀ x, (uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (v : Cell W n) :
    Seed.E (uniform (Cell W n)) (failure sample B v) =
      keyRate χ (decode D B) (keyTapes sample v) :=
  enc_law hw (fun y z => ind (∃ i j, decode D B
    (noise (keyTapes sample v j) (y i) (z i j)) ≠ 0))

end GHS25.Selector.Shift.Frodo
