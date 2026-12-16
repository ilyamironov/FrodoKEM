import SecurityProofs.Figure5.ResidualAverage

/-! The remaining classical Figure 5 event and the full CCA advantage
each reduce to a single adaptive multi-user PKE test. Its user count
and per-user challenge cap are unchanged. -/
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

open Figure5ResidualCPA (base randomTester random_gap random_legal)
open STChallenge (INDComp)
open private rows reference fixed_score mean_avg from SecurityProofs.Figure5.MatchingCCA

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
variable [Fintype D] [Nonempty D] [Fintype PK] [Fintype SK] [SelectableType SS]

private def guessCost (M S : Type) [Fintype M] [Fintype S] (N g : ℕ) : ℝ :=
  (g:ℝ)*(1+(N.choose 2:ℝ)/Fintype.card S)/Fintype.card M +
    ((N:ℝ)*g + N.choose 2) / ((Fintype.card M:ℝ)*Fintype.card S)

private theorem dummy_le (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (dummy : M) (rowsInj : RowBinding w)
    (u cap g d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hd : ∀ pp, Within decapsCost (A pp) d) :
    monitored P w u cap A dummy false ≤ guessCost M S (u*cap) g := by
  unfold monitored
  apply le_trans _ (mean_const (X:=Tape u (rows P w u cap A) D R SS K) _).le
  apply mean_le
  intro x
  let p := STEventTrace.keys P.keygen u
  apply le_trans _ (expect_const p (UTwoKeys.keys_total _ hk _) _).le
  apply exp_mono
  intro ps _
  let pub := fun i => (ps i).1
  have pair : ∀ i m s j n t, tagged w (digestAt x) pub i m s = tagged w (digestAt x) pub j n t →
      m = n ∧ s = t := fun _ _ _ _ _ _ h => (rowsInj _ _ _ _ _ _ h).2
  exact dummy_bound (tagged w (digestAt x) pub) pair (fun i => P.encrypt (pub i))
    (coinsAt x) dummy (u*cap) g d (control P w cap A x pub)
      (controller_fits P w cap A _ _ _ _ pub g d hg hd)

/-- The reduction samples a public simulation tape, runs the CCA
adversary and tests the derivation inputs against the challenge messages.
The tape domain may be chosen independently of the setup. -/
def eventTestAt (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits) :
    (Fin u → PK) → INDComp STBaseIND.Trivial u M C Bool :=
  randomTester P (fun x : Tape u b D R SS K => tagged (u:=u) w (digestAt x))
    coinsAt dummy (fun x => control P w cap A x)

/-- The single-setup version uses the rows reachable from this program. -/
def eventTest (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S) :=
  eventTestAt P w dummy u cap A (rows P w u cap A)

private theorem one_test (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (dummy : M)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) :
    let B := eventTest P w dummy u cap A
    ∃ (legal : probFailure (runROM (Games.indCPA (base P) u cap B)) = 0),
      |monitored P w u cap A dummy true - monitored P w u cap A dummy false| =
        indAdvantage (runROM (Games.indCPA (base P) u cap B)) legal := by
  intro B
  let b := rows P w u cap A
  let tags := fun x : Tape u b D R SS K => tagged (u:=u) w (digestAt x)
  let act := fun x : Tape u b D R SS K => control P w cap A x
  have bounded : ∀ x pub, Quota (act x pub) (fun _ => cap) := by
    intro x pub
    simpa only [act,control,controller,Hist.empty,List.length_nil,Nat.sub_zero] using
      flow_quota P w (digestAt x) (keyAt x) (finalAt x) pub x.2.2.2.1 (A pub)
        (Hist.empty : Hist u cap (C × S))
  exact ⟨random_legal P hk cap tags coinsAt dummy act bounded,
    random_gap P hk cap tags coinsAt dummy act bounded⟩

variable [Fintype C]

/-- Both versions of the final-input test admit the same budget.
Each decapsulation uses at most one final address. -/
theorem reference_to_cpa (full : Bool)
    (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (dummy : M)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w) (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d) :
    let B := eventTest P w dummy u cap A
    ∃ (legal : probFailure (runROM (Games.indCPA (base P) u cap B)) = 0),
    reference P w u cap A (fun k a => score (encode w) full k a [] ∅) ≤
      indAdvantage (runROM (Games.indCPA (base P) u cap B)) legal +
      residualCost u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      duplicate P w u + (g:ℝ) * meanFailure P u + (d:ℝ) * meanSpread P u := by
  intro B
  obtain ⟨legal,h⟩ := one_test P w hk dummy u cap A
  refine ⟨legal,?_⟩
  apply (real_bound full P w hk dummy binding rowsInj u cap g f d A hg hf hd).trans
  have diff := (le_abs_self _).trans_eq h
  have miss := dummy_le P w hk dummy rowsInj u cap g d A hg hd
  unfold guessCost at miss
  unfold charge residualCost
  linarith only [diff,miss]

/-- The residual from the matching-rejection argument. The PKE challenger
has one hidden bit shared across users and all their challenge slots. -/
theorem residual_to_cpa
    (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (dummy : M)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w) (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d) :
    let B := eventTest P w dummy u cap A
    ∃ (legal : probFailure (runROM (Games.indCPA (base P) u cap B)) = 0),
    residual P w u cap A ≤
      indAdvantage (runROM (Games.indCPA (base P) u cap B)) legal +
      residualCost u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      duplicate P w u + (g:ℝ) * meanFailure P u + (d:ℝ) * meanSpread P u :=
  reference_to_cpa false P w hk dummy binding rowsInj u cap g f d A hg hf hd

variable [SelectableType D] [SelectableType (R × K)]

omit [Fintype PK] [Fintype SK] [Fintype C] in
private theorem later_full (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key) (u cap : ℕ) (A : Attack u PK D R K SS C S) :
    (win (laterEvent P w u cap A)).toReal ≤
      reference P w u cap A (fun k a => score (encode w) true k a [] ∅) := by
  let b := rows P w u cap A
  apply (Figure5MatchingWatch.average (markedWith P w (Figure5GameSelected.selectedDec P w) u cap A)
    b Finset.subset_union_left).trans
  unfold reference
  apply mean_le; intro dig
  apply mean_le; intro r
  rw [mean_comm]
  apply mean_le; intro f
  simp_rw [fixed_score P w same u cap A b dig r f]
  rw [mean_avg]

/-- Joint classical Figure 5 CCA reduction. Count rejections and
acceptances in the same final-address budget, including implicit rejection. -/
theorem cca_to_cpa (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0) (dummy : M)
    (same : w.fallback = w.key)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (pair : Figure5G2Tracked.PairSuffix w) (binds : Figure5PriorInputs.Binds w)
    (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d)
    (ok : probFailure (runROM (indCCA (saltedFO P w) u cap A)) = 0) :
    let B := eventTest P w dummy u cap A
    ∃ (legal : probFailure (runROM (Games.indCPA (base P) u cap B)) = 0),
    indAdvantage (runROM (indCCA (saltedFO P w) u cap A)) ok ≤
      indAdvantage (runROM (Games.indCPA (base P) u cap B)) legal +
      overhead u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      duplicate P w u + (g:ℝ) * meanFailure P u + (d:ℝ) * meanSpread P u := by
  intro B
  obtain ⟨legal,h⟩ := reference_to_cpa true P w hk dummy binding rowsInj u cap g f d A hg hf hd
  refine ⟨legal,?_⟩
  apply (Figure5EarlierFinal.to_later P w pair binds u cap g f d A hg hf hd ok).trans
  apply (add_le_add (le_refl _) ((later_full P w same u cap A).trans h)).trans_eq
  unfold overhead
  ring

end
end Frodo.Security.Figure5Matching
