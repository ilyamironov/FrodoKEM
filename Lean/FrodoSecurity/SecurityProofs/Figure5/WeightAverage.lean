import SecurityProofs.Figure5.WeightFixed
import SecurityProofs.Figure5.WeightReference

/-! Exchange the order of the public tape and key averages. Summing
the public visit count times the corresponding key's rate gives exactly
the expected public-path charge. -/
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

open private rows reference from SecurityProofs.Figure5.MatchingCCA

open private combine exp_add exp_scale from SecurityProofs.Figure5.ResidualAverage
open private mean_dot from SecurityProofs.Figure5.WeightVisits

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
variable [Fintype D] [Nonempty D] {b : Finset Bits}

omit [Nonempty M] [Nonempty S] in
private theorem mean_visitCost (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits) (ps : Pairs u PK SK) :
    mean (fun x : Tape u b D R SS K => visitCost P w cap A (digestAt x) (coinsAt x)
      (keyAt x) (finalAt x) x.2.2.2.1 ps) =
      ∑ i, visitsAt P w u cap A b (fun j => (ps j).1) i * userRate P (ps i) := by
  unfold visitsAt
  rw [← mean_dot]
  apply congrArg mean
  funext x
  unfold visitCost
  dsimp only
  split
  · exact reward_eq ..
  · simp

variable [Fintype C] [SelectableType D] [SelectableType (R × K)] [SelectableType SS]

omit [SelectableType D] [SelectableType (R × K)] in
private theorem byKeys_weighted (full : Bool) (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d)
    (b : Finset Bits) (big : rows P w u cap A ⊆ b)
    (ps : Pairs u PK SK) (hp : probOutput (STEventTrace.keys P.keygen u) ps ≠ 0) :
    mean (fun x : Tape u b D R SS K => score (encode w) full (keyAt x) (build P w u cap A x ps) [] ∅) ≤
      mean (fun x : Tape u b D R SS K => testScore P w cap A dummy true x ps +
        visitCost P w cap A (digestAt x) (coinsAt x) (keyAt x) (finalAt x) x.2.2.2.1 ps) +
        charge S K (u*cap) (f+d) + (d:ℝ)*spreadRate P ps +
        (collision (fun i => w.pk (ps i).1) + (u.choose 2 : ℝ) / Fintype.card D) := by
  let pub := fun i => (ps i).1
  have cover (a : D) (m : M) (s : S) : w.digest a ++ w.msg m ++ w.salt s ∈ b :=
    big <| Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,m,s),Finset.mem_univ _,rfl⟩))
  apply combine _ (fun x => readRisk (keyAt x) (build P w u cap A x ps) ∅ ∅) _
    (fun t => collision (fun i => extend b (defaultD D) t (w.pk (pub i))))
  · intro t r z fb
    exact keys_bound full P w binding cap A f d hf hd b cover
      (fun _ => (Classical.choice (inferInstance : Nonempty (R × K))).2)
      (extend b (defaultD D) t) (extend b (defaultR R K) r) (extend b (defaultD SS) z) fb ps
  · intro t z fb k
    exact coins_weighted P w rowsInj dummy cap A g d hg hd b cover (defaultR R K)
      (extend b (defaultD D) t) (extend b (fun _ => (Classical.choice (inferInstance : Nonempty (R × K))).2) k)
      (extend b (defaultD SS) z) fb ps
  · have h := digest_bound _ b (fun i => big (rows_cover_keys P w u cap A ps hp i)) (defaultD D)
    refine le_trans ?_ (h.trans ?_)
    · apply mean_le; intro t
      unfold collision pub
      split_ifs <;> exact le_rfl
    · apply add_le_add _ le_rfl
      unfold collision
      split_ifs <;> exact le_rfl

variable [Fintype PK] [Fintype SK]

def monitoredAt (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits) (dummy : M) (bit : Bool) : ℝ :=
  mean fun x : Tape u b D R SS K =>
    Figure5ResidualCPA.risk P (tagged w (digestAt x)) (coinsAt x) dummy (control P w cap A x) bit

/-- For each user charge its expected visits at that user's rate.
The same full event covers the residual and the later CCA comparison. -/
theorem real_weighted (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (same : w.fallback = w.key)
    (dummy : M) (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (b : Finset Bits) (big : rows P w u cap A ⊆ b)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d) :
    reference P w u cap A (fun k a => score (encode w) true k a [] ∅) ≤
      monitoredAt P w u cap A b dummy true + weighted P w u cap A b + charge S K (u*cap) (f+d) +
        (d:ℝ)*meanSpread P u + (duplicate P w u + (u.choose 2 : ℝ) / Fintype.card D) := by
  let p := STEventTrace.keys P.keygen u
  have total : probFailure p = 0 := UTwoKeys.keys_total _ hk _
  let F (ps : Pairs u PK SK) := mean (fun x : Tape u b D R SS K =>
    testScore P w cap A dummy true x ps +
    visitCost P w cap A (digestAt x) (coinsAt x) (keyAt x) (finalAt x) x.2.2.2.1 ps) +
    charge S K (u*cap) (f+d) + (d:ℝ)*spreadRate P ps +
    (collision (fun i => w.pk (ps i).1) + (u.choose 2 : ℝ) / Fintype.card D)
  rw [common_cover P w same u cap A b big,mean_expect]
  apply le_trans (b := expect p F)
  · exact exp_mono p _ _ fun ps hp =>
      byKeys_weighted true P w dummy binding rowsInj u cap g f d A hg hf hd b big ps hp
  · unfold F
    simp only [mean_add_pointwise, mean_visitCost, exp_add, exp_scale, expect_const p total]
    rw [← mean_expect]
    exact le_rfl

end
end Frodo.Security.Figure5Matching
