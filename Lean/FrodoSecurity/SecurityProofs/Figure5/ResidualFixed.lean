import SecurityProofs.Figure5.ResidualBridge
import SecurityProofs.Figure5.ResidualCoupling
import SecurityProofs.Figure5.ResidualRates
import SecurityProofs.Figure5.ResidualCount
import SecurityProofs.Figure5.ResidualCPA
import SecurityProofs.Figure5.MatchingCCA

/-! Fixed-key comparison. Average first over the prekeys to isolate
derivation reads, then over the independent encryption coins to switch
from real decapsulation to the public re-encryption list. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game DeferredSampling
open Figure5CrossReject (win publicG₂ decapsCost)
open Figure5EarlierFinal (publicF laterEvent)
open UCCAAverage (expect mean_expect expect_const)
open USimulation (Within)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {PK SK C M S D R K SS : Type} {u cap : ℕ}

def tagged (w : Wire PK C M S D K K) (digest : Bits → D) (pub : Fin u → PK) : Row u M S :=
  fun i m s => w.digest (digest (w.pk (pub i))) ++ w.msg m ++ w.salt s

def RowBinding (w : Wire PK C M S D K K) : Prop :=
  ∀ d m s e n t, w.digest d ++ w.msg m ++ w.salt s = w.digest e ++ w.msg n ++ w.salt t →
    d = e ∧ m = n ∧ s = t

def collision (f : Fin u → D) : ℝ := if Function.Injective f then 0 else 1

abbrev Pairs (u : ℕ) (PK SK : Type) := Fin u → PK × SK

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]

def controller (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (cap : ℕ) (A : Attack u PK D R K SS C S) (digest : Bits → D) (k : Bits → K)
    (finalHash : Bits → SS) (fb : Fin u → K) (pub : Fin u → PK) : Flow u C S R :=
  publicFlow P w digest k finalHash pub fb (A pub) (Hist.empty : Hist u cap (C × S))

def path (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (cap : ℕ) (A : Attack u PK D R K SS C S) (digest : Bits → D) (coins : Bits → R)
    (finalHash : Bits → SS) (fb : Fin u → K) (ps : Pairs u PK SK) : Tree C S K :=
  compile P w digest coins finalHash
    (fun i => ((ps i).1,(ps i).2,(ps i).1,fb i,digest (w.pk (ps i).1)))
    (A fun i => (ps i).1) (Hist.empty : Hist u cap (C × S))

omit [Fintype K] [Nonempty K] [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
  [Fintype M] [Nonempty M] in
theorem controller_fits (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (cap : ℕ) (A : Attack u PK D R K SS C S) (digest : Bits → D) (k : Bits → K)
    (finalHash : Bits → SS) (fb : Fin u → K) (pub : Fin u → PK)
    (g d : ℕ) (hg : ∀ pp, Within publicG₂ (A pp) g) (hd : ∀ pp, Within decapsCost (A pp) d) :
    Fits (controller P w cap A digest k finalHash fb pub) (u*cap) g d := by
  simpa only [controller,Hist.empty,List.length_nil,Finset.sum_const_zero,Nat.sub_zero] using
    flow_fits P w digest k finalHash pub fb (A pub) (Hist.empty : Hist u cap (C × S)) g d (hg _) (hd _)

variable [Fintype C]

omit [Fintype K] [Nonempty K] in
theorem coins_bound (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (rowsInj : RowBinding w) (dummy : M)
    (cap : ℕ) (A : Attack u PK D R K SS C S)
    (g d : ℕ) (hg : ∀ pp, Within publicG₂ (A pp) g) (hd : ∀ pp, Within decapsCost (A pp) d)
    (b : Finset Bits) (cover : ∀ a m s, w.digest a ++ w.msg m ++ w.salt s ∈ b)
    (outside : Bits → R) (digest : Bits → D) (k : Bits → K)
    (finalHash : Bits → SS) (fb : Fin u → K) (ps : Pairs u PK SK) :
    let pub := fun i => (ps i).1
    mean (fun r : b → R => readRisk k (path P w cap A digest (extend b outside r) finalHash fb ps) ∅ ∅) ≤
      mean (fun r : b → R => trial (tagged w digest pub) (fun i => P.encrypt (pub i))
        (extend b outside r) dummy true (controller P w cap A digest k finalHash fb pub) ∅ ∅) +
      ((g:ℝ) * failureRate P ps + (d:ℝ) * spreadRate P ps) +
      collision (fun i => digest (w.pk (pub i))) := by
  intro pub
  unfold collision
  by_cases dist : Function.Injective (fun i => digest (w.pk (pub i)))
  · rw [ite_eq_left dist,add_zero]
    have inj : ∀ i m s j n t, tagged w digest pub i m s = tagged w digest pub j n t →
        i = j ∧ m = n ∧ s = t := by
      intro i m s j n t e
      obtain ⟨hdig,hm⟩ := rowsInj _ _ _ _ _ _ e
      exact ⟨dist hdig, hm⟩
    apply (mean_le _ _ (fun r : b → R => readRisk_le_actual (cap:=cap) P w digest
      (extend b outside r) k finalHash pub (fun i => (ps i).2) fb (A pub) inj)).trans
    apply couple (tagged w digest pub) inj (fun i => P.encrypt (pub i)) (fun i => P.decrypt (ps i).2)
      dummy b (fun _ _ _ => cover _ _ _) outside (u*cap) g d _
      (controller_fits P w cap A digest k finalHash fb pub g d hg hd) _ _
      (failure_nn P ps) (spread_nn P ps)
    · exact failure_le P ps
    · intro i m c
      apply le_trans _ (spread_le P ps i m c)
      apply mean_le; intro r
      by_cases he : c = P.encrypt (ps i).1 m r <;> simp only [pub,he,↓reduceIte,le_refl]
  · rw [ite_eq_right dist]
    apply le_trans (b := 1)
    · exact (mean_le _ _ fun r => readRisk_le_one _ _ _ _).trans_eq (mean_const _)
    · apply le_add_of_nonneg_left
      apply add_nonneg
      · exact (mean_const 0).symm.trans_le (mean_le _ _ fun r => trial_nn ..)
      · exact add_nonneg (mul_nonneg (by positivity) (failure_nn P ps))
          (mul_nonneg (by positivity) (spread_nn P ps))

omit [Fintype C] [Fintype R] [Nonempty R] in
theorem keys_bound (full : Bool) (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (cap : ℕ) (A : Attack u PK D R K SS C S)
    (f d : ℕ) (hf : ∀ pp, Within publicF (A pp) f) (hd : ∀ pp, Within decapsCost (A pp) d)
    (b : Finset Bits) (cover : ∀ a m s, w.digest a ++ w.msg m ++ w.salt s ∈ b)
    (outside : Bits → K) (digest : Bits → D) (coins : Bits → R)
    (finalHash : Bits → SS) (fb : Fin u → K) (ps : Pairs u PK SK) :
    let a := path P w cap A digest coins finalHash fb ps
    mean (fun t : b → K => score (encode w) full (extend b outside t) a [] ∅) ≤
      mean (fun t : b → K => readRisk (extend b outside t) a ∅ ∅) + charge S K (u*cap) (f+d) := by
  intro a
  have h := final_budget P w digest coins finalHash
    (fun i => ((ps i).1,(ps i).2,(ps i).1,fb i,digest (w.pk (ps i).1)))
    (A fun i => (ps i).1) (Hist.empty : Hist u cap (C × S)) b cover full f d (hf _) (hd _)
  apply residual_count full (encode w) binding (u*cap) (f+d) b a _ outside
  simpa only [a,path,Hist.empty,List.length_nil,Finset.sum_const_zero,Nat.sub_zero] using h

end
end Frodo.Security.Figure5Matching
