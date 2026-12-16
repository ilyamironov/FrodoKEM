import SecurityProofs.Shared.DeferredSampling

/-! Failure and ciphertext mass for a fixed list of key pairs. Each
probability averages over uniform encryption coins before the maximization. -/
namespace Frodo.Security.Figure5Matching
open Games DeferredSampling
noncomputable section

section
variable {X : Type} [Fintype X]

/-- Include zero so the maximum is defined even with no users. -/
private def peak (f : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : Option X => x.elim 0 f)

private theorem peak_nn (f : X → ℝ) : 0 ≤ peak f :=
  Finset.le_sup' (fun x : Option X => x.elim 0 f) (Finset.mem_univ none)

private theorem le_peak (f : X → ℝ) (x : X) : f x ≤ peak f :=
  Finset.le_sup' (fun y : Option X => y.elim 0 f) (Finset.mem_univ (some x))

private theorem peak_le (f : X → ℝ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ x, f x ≤ d) : peak f ≤ d := by
  apply Finset.sup'_le
  rintro (_ | x) _
  · exact hd
  · exact h x
end

variable {u : ℕ} {PK SK C M R : Type} [Fintype M] [Fintype R]
  (P : ExplicitPKE PK SK C M R) (ps : Fin u → PK × SK)

section
variable [DecidableEq M]

/-- Worst decryption failure probability over users and messages. -/
def failureRate : ℝ :=
  peak fun x : Fin u × M =>
    mean fun r => if P.decrypt (ps x.1).2 (P.encrypt (ps x.1).1 x.2 r) ≠ x.2 then 1 else 0

theorem failure_nn : 0 ≤ failureRate P ps := peak_nn _

theorem failure_le (i : Fin u) (m : M) :
    mean (fun r => if P.decrypt (ps i).2 (P.encrypt (ps i).1 m r) ≠ m then (1 : ℝ) else 0) ≤
      failureRate P ps :=
  le_peak _ (i, m)

theorem failureRate_le {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i m, mean (fun r =>
      if P.decrypt (ps i).2 (P.encrypt (ps i).1 m r) ≠ m then (1 : ℝ) else 0) ≤ d) :
    failureRate P ps ≤ d :=
  peak_le _ hd fun x => h x.1 x.2
end

section
variable [Fintype C] [DecidableEq C]

/-- Largest probability of any one ciphertext over users and messages. -/
def spreadRate : ℝ :=
  peak fun x : Fin u × M × C =>
    mean fun r => if x.2.2 = P.encrypt (ps x.1).1 x.2.1 r then 1 else 0

theorem spread_nn : 0 ≤ spreadRate P ps := peak_nn _

theorem spread_le (i : Fin u) (m : M) (c : C) :
    mean (fun r => if c = P.encrypt (ps i).1 m r then (1 : ℝ) else 0) ≤ spreadRate P ps :=
  le_peak _ (i, m, c)

theorem spreadRate_le {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i m c, mean (fun r => if c = P.encrypt (ps i).1 m r then (1 : ℝ) else 0) ≤ d) :
    spreadRate P ps ≤ d :=
  peak_le _ hd fun x => h x.1 x.2.1 x.2.2
end

end
end Frodo.Security.Figure5Matching
