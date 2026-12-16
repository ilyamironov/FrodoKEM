import SecurityProofs.Figure5.WeightDefs

/-! The secret-key comparison pays the selected user's rate along
the public path. Distinct digests are needed only for this comparison. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game DeferredSampling
open Figure5CrossReject (publicG₂ decapsCost)
open USimulation (Within)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {PK SK C M S D R K SS : Type} {u cap : ℕ}

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]

/-- The charge on one tape is zero when the digest-collision term
already covers the entire execution. -/
def visitCost (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (cap : ℕ) (A : Attack u PK D R K SS C S)
    (digest : Bits → D) (coins : Bits → R) (k : Bits → K)
    (finalHash : Bits → SS) (fb : Fin u → K) (ps : Pairs u PK SK) : ℝ :=
  let pub := fun i => (ps i).1
  if Function.Injective (fun i => digest (w.pk (pub i))) then
    reward (fun i => userRate P (ps i)) (tagged w digest pub) (fun i => P.encrypt (pub i))
      coins (controller P w cap A digest k finalHash fb pub) ∅
  else 0

variable [Fintype C]

omit [Fintype K] [Nonempty K] in
theorem coins_weighted (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (rowsInj : RowBinding w) (dummy : M)
    (cap : ℕ) (A : Attack u PK D R K SS C S)
    (g d : ℕ) (hg : ∀ pp, Within publicG₂ (A pp) g) (hd : ∀ pp, Within decapsCost (A pp) d)
    (b : Finset Bits) (cover : ∀ a m s, w.digest a ++ w.msg m ++ w.salt s ∈ b)
    (outside : Bits → R) (digest : Bits → D) (k : Bits → K)
    (finalHash : Bits → SS) (fb : Fin u → K) (ps : Pairs u PK SK) :
    let pub := fun i => (ps i).1
    mean (fun r : b → R => readRisk k (path P w cap A digest (extend b outside r) finalHash fb ps) ∅ ∅) ≤
      mean (fun r : b → R => trial (tagged w digest pub) (fun i => P.encrypt (pub i))
        (extend b outside r) dummy true (controller P w cap A digest k finalHash fb pub) ∅ ∅ +
        visitCost P w cap A digest (extend b outside r) k finalHash fb ps) +
      (d:ℝ) * spreadRate P ps +
      collision (fun i => digest (w.pk (pub i))) := by
  intro pub
  unfold collision visitCost
  dsimp only [pub]
  by_cases dist : Function.Injective (fun i => digest (w.pk (ps i).1))
  · simp only [ite_eq_left dist, add_zero]
    have inj : ∀ i m s j n t, tagged w digest pub i m s = tagged w digest pub j n t →
        i = j ∧ m = n ∧ s = t := by
      intro i m s j n t e
      obtain ⟨hdig,hm⟩ := rowsInj _ _ _ _ _ _ e
      exact ⟨dist hdig, hm⟩
    apply (mean_le _ _ (fun r : b → R => readRisk_le_actual (cap:=cap) P w digest
      (extend b outside r) k finalHash pub (fun i => (ps i).2) fb (A pub) inj)).trans
    apply couple_weighted (tagged w digest pub) inj (fun i => P.encrypt (pub i)) (fun i => P.decrypt (ps i).2)
      dummy b (fun _ _ _ => cover _ _ _) outside (u*cap) g d _
      (controller_fits P w cap A digest k finalHash fb pub g d hg hd)
      (fun i => userRate P (ps i)) _ (fun i => failure_nn P (fun _ : Fin 1 => ps i)) (spread_nn P ps)
    · intro i m
      exact failure_le P (fun _ : Fin 1 => ps i) 0 m
    · intro i m c
      apply le_trans _ (spread_le P ps i m c)
      apply mean_le; intro r
      by_cases he : c = P.encrypt (ps i).1 m r <;> simp only [pub,he,↓reduceIte,le_refl]
  · simp only [ite_eq_right dist, add_zero]
    apply le_trans (b := 1)
    · exact (mean_le _ _ fun r => readRisk_le_one _ _ _ _).trans_eq (mean_const _)
    · apply le_add_of_nonneg_left
      apply add_nonneg
      · exact (mean_const 0).symm.trans_le (mean_le _ _ fun r => trial_nn ..)
      · exact mul_nonneg (by positivity) (spread_nn P ps)

end
end Frodo.Security.Figure5Matching
