import SecurityProofs.Figure5.ResidualMixture
import SecurityProofs.Figure5.ResidualCCA

/-! Composition with a public setup shared by the PKE and the reduction.
The signed CPA probabilities are averaged before taking an absolute value. -/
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
open private later_full dummy_le guessCost from SecurityProofs.Figure5.ResidualCCA

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
variable [Fintype D] [Nonempty D] [Fintype PK] [Fintype SK] [SelectableType SS]
variable {T : Type} [Fintype T]

/-- The same public setup is used by every user and by the test. -/
def sharedCPA (μ : PMF T) (P : T → ExplicitPKE PK SK C M R) (u cap : ℕ)
    (B : T → (Fin u → PK) → INDComp STBaseIND.Trivial u M C Bool) :=
  NoiseMixture.mixture μ (fun t => runROM (indCPA (base (P t)) u cap (B t)))

private theorem setup_test (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K) (hk : ∀ t, probFailure (P t).keygen = 0) (dummy : M)
    (u cap : ℕ) (A : T → Attack u PK D R K SS C S) :
    let B := fun t => eventTest (P t) w dummy u cap (A t)
    ∃ (legal : sharedCPA μ P u cap B none = 0),
    mean μ (fun t => monitored (P t) w u cap (A t) dummy true) ≤
      advantage (sharedCPA μ P u cap B) legal +
      mean μ (fun t => monitored (P t) w u cap (A t) dummy false) := by
  intro B
  let X := fun t => Tape u (rows (P t) w u cap (A t)) D R SS K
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

/-- In the shared setup a single CPA advantage covers the reference
experiment. Both uncharged and charged fallback comparisons are supported. -/
theorem reference_shared (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K) (hk : ∀ t, probFailure (P t).keygen = 0) (dummy : M)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w) (u cap g f d : ℕ) (A : T → Attack u PK D R K SS C S)
    (hg : ∀ t pp, Within publicG₂ (A t pp) g) (hf : ∀ t pp, Within publicF (A t pp) f)
    (hd : ∀ t pp, Within decapsCost (A t pp) d) :
    let B := fun t => eventTest (P t) w dummy u cap (A t)
    ∃ (legal : sharedCPA μ P u cap B none = 0),
    ∀ full : Bool, mean μ (fun t => reference (P t) w u cap (A t) (fun k a => score (encode w) full k a [] ∅)) ≤
      advantage (sharedCPA μ P u cap B) legal +
      residualCost u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      mean μ (fun t => duplicate (P t) w u) +
      (g:ℝ) * mean μ (fun t => meanFailure (P t) u) + (d:ℝ) * mean μ (fun t => meanSpread (P t) u) := by
  intro B
  obtain ⟨legal,h⟩ := setup_test μ P w hk dummy u cap A
  refine ⟨legal,?_⟩
  intro full
  have hb := mean_mono μ (fun t _ => real_bound full (P t) w (hk t) dummy binding rowsInj u cap g f d
    (A t) (hg t) (hf t) (hd t))
  have hm := mean_mono μ (fun t _ => dummy_le (P t) w (hk t) dummy rowsInj u cap g d (A t) (hg t) (hd t))
  simp only [mean_add,mean_scale,const_mean] at hb hm
  apply hb.trans
  unfold guessCost at hm
  unfold charge residualCost
  linarith only [hm,h]

variable [SelectableType D] [SelectableType (R × K)]

/-- A common public setup, one common hidden bit, and the same user
and challenge caps in the two games. One test bounds both the residual
and the full CCA advantage. -/
theorem cca_shared (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (w : Wire PK C M S D K K) (hk : ∀ t, probFailure (P t).keygen = 0) (dummy : M)
    (same : w.fallback = w.key)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (pair : Figure5G2Tracked.PairSuffix w) (binds : Figure5PriorInputs.Binds w)
    (u cap g f d : ℕ) (A : T → Attack u PK D R K SS C S)
    (hg : ∀ t pp, Within publicG₂ (A t pp) g) (hf : ∀ t pp, Within publicF (A t pp) f)
    (hd : ∀ t pp, Within decapsCost (A t pp) d)
    (ok : NoiseMixture.mixture μ (fun t => runROM (indCCA (saltedFO (P t) w) u cap (A t))) none = 0) :
    let B := fun t => eventTest (P t) w dummy u cap (A t)
    ∃ (legal : sharedCPA μ P u cap B none = 0),
    max (mean μ (fun t => residual (P t) w u cap (A t)))
        (advantage (NoiseMixture.mixture μ (fun t => runROM (indCCA (saltedFO (P t) w) u cap (A t)))) ok) ≤
      advantage (sharedCPA μ P u cap B) legal +
      overhead u (u*cap) g f d (Fintype.card M) (Fintype.card S) (Fintype.card K) (Fintype.card D) +
      mean μ (fun t => duplicate (P t) w u) +
      (g:ℝ) * mean μ (fun t => meanFailure (P t) u) + (d:ℝ) * mean μ (fun t => meanSpread (P t) u) := by
  intro B
  obtain ⟨legal,hboth⟩ := reference_shared μ P w hk dummy binding rowsInj u cap g f d A hg hf hd
  refine ⟨legal,?_⟩
  let early := Figure5EarlierFinal.bound (u*cap) (g+d) (f+d)
    (Fintype.card M) (Fintype.card S) (Fintype.card K)
  apply max_le
  · apply (hboth false).trans
    unfold overhead
    have nn : 0 ≤ early := by unfold early Figure5EarlierFinal.bound; positivity
    unfold early at nn
    linarith only [nn]
  have h := hboth true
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
