import SecurityProofs.Figure5.WeightAverage

/-! One multi-target CPA test covers the residual and full CCA game.
Its tape is fixed independently of the public table used for expansion. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec Figure5Game
open Figure5CrossReject (win publicG₂ decapsCost)
open Figure5EarlierFinal (publicF laterEvent)
open Figure5MixtureSecurity (mean mean_add mean_scale mean_mono const_mean advantage normalized_le)
open USimulation (Within)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {PK SK C M S D R K SS : Type} {u cap : ℕ}

open Figure5ResidualCPA (base randomTester mixture_le mixture_legal)
open STChallenge (INDComp)
open private rows reference from SecurityProofs.Figure5.MatchingCCA
open private later_full guessCost from SecurityProofs.Figure5.ResidualCCA

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
variable [Fintype D] [Nonempty D] [Fintype PK] [Fintype SK]
variable {T : Type} [Fintype T]

private theorem dummy_at (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (dummy : M) (rowsInj : RowBinding w)
    (u cap g d : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hd : ∀ pp, Within decapsCost (A pp) d) :
    monitoredAt P w u cap A b dummy false ≤ guessCost M S (u*cap) g := by
  unfold monitoredAt
  apply le_trans _ (DeferredSampling.mean_const (X:=Tape u b D R SS K) _).le
  apply DeferredSampling.mean_le
  intro x
  let p := STEventTrace.keys P.keygen u
  apply le_trans _ (UCCAAverage.expect_const p (UTwoKeys.keys_total _ hk _) _).le
  apply exp_mono
  intro ps _
  let pub := fun i => (ps i).1
  have pair : ∀ i m s j n t, tagged w (digestAt x) pub i m s = tagged w (digestAt x) pub j n t →
      m = n ∧ s = t := fun _ _ _ _ _ _ h => (rowsInj _ _ _ _ _ _ h).2
  exact dummy_bound (tagged w (digestAt x) pub) pair (fun i => P.encrypt (pub i))
    (coinsAt x) dummy (u*cap) g d (control P w cap A x pub)
      (controller_fits P w cap A _ _ _ _ pub g d hg hd)

private theorem setup_test_at (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K) (hk : ∀ t, probFailure (P t).keygen = 0) (dummy : M)
    (u cap : ℕ) (A : T → Attack u PK D R K SS C S) (b : Finset Bits) :
    let B := fun t => eventTestAt (P t) w dummy u cap (A t) b
    ∃ (legal : sharedCPA μ P u cap B none = 0),
    mean μ (fun t => monitoredAt (P t) w u cap (A t) b dummy true) ≤
      advantage (sharedCPA μ P u cap B) legal +
      mean μ (fun t => monitoredAt (P t) w u cap (A t) b dummy false) := by
  intro B
  let X := fun _ : T => Tape u b D R SS K
  let tag := fun t (x : X t) => tagged (u:=u) w (digestAt x)
  let act := fun t (x : X t) => control (P t) w cap (A t) x
  let coins := fun t (x : X t) => coinsAt x
  have bounded : ∀ t x pub, Quota (act t x pub) (fun _ => cap) := by
    intro t x pub
    simpa only [act,control,controller,Hist.empty,List.length_nil,Nat.sub_zero] using
      flow_quota (P t) w (digestAt x) (keyAt x) (finalAt x) pub x.2.2.2.1
        (A t pub) (Hist.empty : Hist u cap (C × S))
  exact ⟨mixture_legal (X:=X) μ P hk cap tag coins dummy act bounded,
    mixture_le (X:=X) μ P hk cap tag coins dummy act bounded⟩

variable [Fintype C]

variable [SelectableType SS] [SelectableType D] [SelectableType (R × K)]

private theorem reference_weighted (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K) (hk : ∀ t, probFailure (P t).keygen = 0) (dummy : M)
    (same : w.fallback = w.key)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w) (u cap g f d : ℕ) (A : T → Attack u PK D R K SS C S)
    (b : Finset Bits) (big : ∀ t, rows (P t) w u cap (A t) ⊆ b)
    (hg : ∀ t pp, Within publicG₂ (A t pp) g) (hf : ∀ t pp, Within publicF (A t pp) f)
    (hd : ∀ t pp, Within decapsCost (A t pp) d) :
    let B := fun t => eventTestAt (P t) w dummy u cap (A t) b
    ∃ (legal : sharedCPA μ P u cap B none = 0),
    mean μ (fun t => reference (P t) w u cap (A t) (fun k a => score (encode w) true k a [] ∅)) ≤
      advantage (sharedCPA μ P u cap B) legal +
      residualCost u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      mean μ (fun t => duplicate (P t) w u) +
      mean μ (fun t => weighted (P t) w u cap (A t) b) + (d:ℝ) * mean μ (fun t => meanSpread (P t) u) := by
  intro B
  obtain ⟨legal,h⟩ := setup_test_at μ P w hk dummy u cap A b
  refine ⟨legal,?_⟩
  have hb := mean_mono μ (fun t _ => real_weighted (P t) w (hk t) same dummy binding rowsInj u cap g f d
    (A t) b (big t) (hg t) (hf t) (hd t))
  have hm := mean_mono μ (fun t _ => dummy_at (P t) w (hk t) dummy rowsInj u cap g d (A t) b (hg t) (hd t))
  simp only [mean_add,mean_scale,const_mean] at hb hm
  apply hb.trans
  unfold guessCost at hm
  unfold charge residualCost
  linarith only [hm,h]

/-- A common public setup, one common hidden bit, and the same user
and challenge caps in the two games. One test bounds both the residual
and the full CCA advantage. -/
theorem cca_shared_weighted (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K) (hk : ∀ t, probFailure (P t).keygen = 0) (dummy : M)
    (same : w.fallback = w.key)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (pair : Figure5G2Tracked.PairSuffix w) (binds : Figure5PriorInputs.Binds w)
    (u cap g f d : ℕ) (A : T → Attack u PK D R K SS C S)
    (b : Finset Bits) (big : ∀ t, rows (P t) w u cap (A t) ⊆ b)
    (hg : ∀ t pp, Within publicG₂ (A t pp) g) (hf : ∀ t pp, Within publicF (A t pp) f)
    (hd : ∀ t pp, Within decapsCost (A t pp) d)
    (ok : NoiseMixture.mixture μ (fun t => runROM (indCCA (saltedFO (P t) w) u cap (A t))) none = 0) :
    let B := fun t => eventTestAt (P t) w dummy u cap (A t) b
    ∃ (legal : sharedCPA μ P u cap B none = 0),
    max (mean μ (fun t => residual (P t) w u cap (A t)))
        (advantage (NoiseMixture.mixture μ (fun t => runROM (indCCA (saltedFO (P t) w) u cap (A t)))) ok) ≤
      advantage (sharedCPA μ P u cap B) legal +
      overhead u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      mean μ (fun t => duplicate (P t) w u) +
      mean μ (fun t => weighted (P t) w u cap (A t) b) + (d:ℝ) * mean μ (fun t => meanSpread (P t) u) := by
  intro B
  obtain ⟨legal,h⟩ := reference_weighted μ P w hk dummy same binding rowsInj u cap g f d A b big hg hf hd
  refine ⟨legal,?_⟩
  let early := Figure5EarlierFinal.bound (u*cap) (g+d) (f+d)
    (Fintype.card M) (Fintype.card S) (Fintype.card K)
  apply max_le
  · apply (mean_mono μ (fun t _ => residual_le_full (P t) w u cap (A t))).trans
    apply h.trans
    unfold overhead
    have nn : 0 ≤ early := by unfold early Figure5EarlierFinal.bound; positivity
    unfold early at nn
    linarith only [nn]
  let late := fun t => reference (P t) w u cap (A t) (fun k a => score (encode w) true k a [] ∅)
  apply (normalized_le μ _ ok (fun t => early + late t) ?_).trans
  · rw [mean_add,const_mean]
    apply (add_le_add (le_refl early) h).trans_eq
    unfold overhead early
    ring
  · intro t ht
    apply (Figure5EarlierFinal.to_later (P t) w pair binds u cap g f d (A t)
      (hg t) (hf t) (hd t) _).trans
    exact add_le_add le_rfl (later_full (P t) w same u cap (A t))

end
end Frodo.Security.Figure5Matching
