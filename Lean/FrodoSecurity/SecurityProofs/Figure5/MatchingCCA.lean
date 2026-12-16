import SecurityProofs.Figure5.MatchingCount
import SecurityProofs.Figure5.MatchingFixed
import SecurityProofs.Figure5.MatchingTables

/-! Classical Figure 5 CCA. Keep the existing price of overlaps at issuance.
Split off later rejection hits on still-unread prekeys, using the complete
ciphertext to count candidates. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec DeferredSampling Figure5Game Figure5MatchingWatch
open Figure5CrossReject (win publicG₂ decapsCost)
open Figure5EarlierFinal (publicF laterEvent bound)
open USimulation (Within)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000

variable {X Y : Type}

private def avg (p : ProbComp X) (f : X → ℝ) : ℝ :=
  ∑ x ∈ p.finSupport, (probOutput p x).toReal * f x

private theorem bind_avg (p : ProbComp X) (f : X → ProbComp Bool) :
    (win (p >>= f)).toReal = avg p (fun x => (win (f x)).toReal) := by
  unfold win avg
  rw [probOutput_bind_eq_sum_finSupport, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
  simp only [ENNReal.toReal_mul]

private theorem mean_avg [Fintype Y] (p : ProbComp X) (f : X → Y → ℝ) :
    mean (fun y => avg p (fun x => f x y)) = avg p (fun x => mean (f x)) := by
  unfold mean avg
  rw [Finset.sum_comm]
  simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc]

private theorem avg_upper (p : ProbComp X) (f : X → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ x, f x ≤ z) : avg p f ≤ z := by
  have mass : avg p (fun _ => 1) ≤ 1 := by
    have ht := ENNReal.toReal_mono ENNReal.one_ne_top
      (show win (p >>= fun _ => pure true) ≤ 1 from probOutput_le_one)
    rw [bind_avg, ENNReal.toReal_one] at ht
    simpa [win] using ht
  apply le_trans (b := avg p (fun _ => z))
  · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg
  · unfold avg at *
    simp only [← Finset.sum_mul, mul_one] at *
    exact mul_le_of_le_one_left hz mass

private theorem mean_upper [Fintype X] [Nonempty X] (f : X → ℝ) (z : ℝ) (h : ∀ x, f x ≤ z) :
    mean f ≤ z :=
  (mean_le f (fun _ => z) h).trans_eq (mean_const z)

private theorem avg_split (p : ProbComp X) (f g h : X → ℝ) (le : ∀ x, f x ≤ g x + h x) :
    avg p f ≤ avg p g + avg p h := by
  unfold avg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le x) ENNReal.toReal_nonneg

def charge (S K : Type) [Fintype S] [Fintype K] (N q : ℕ) : ℝ :=
  (q : ℝ) * (1 + (N.choose 2 : ℝ) / Fintype.card S) / Fintype.card K

variable {PK SK C M S D R K SS : Type} [DecidableEq C] [DecidableEq S]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]
  [SelectableType D] [SelectableType (R × K)] [SelectableType SS]

private def rows (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) : Finset Bits :=
  let p := markedWith P w (Figure5GameSelected.selectedDec P w) u cap A
  -- Cover the unstopped random-key execution too. The residual observer can
  -- continue through a rejection on which the full observer would stop.
  Figure5DecapGuessROM.support (watch p ∅) ∪ (Figure5DecapGuessROM.support (restore true p) ∪
    Finset.univ.image (fun x : D × M × S => w.digest x.1 ++ w.msg x.2.1 ++ w.salt x.2.2))

private def trace (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (T : Tables D R K SS)
    (ks : Keys u PK SK K D) : Tree C S K :=
  compile P w T.G₁ (fun x => (T.G₂ x).1) T.F ks (A fun i => (ks i).1)
    (Hist.empty : Hist u cap (C × S))

private def reference (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (test : (Bits → K) → Tree C S K → ℝ) : ℝ :=
  let b := rows P w u cap A
  mean fun d : b → D => mean fun r : b → R => mean fun f : b → SS =>
    let T := fixedRows (K := K) b d r f
    avg (keyDraw P w u T.G₁) fun ks => mean fun k : b → K =>
      test (extend b (fun y => (T.G₂ y).2) k) (trace P w u cap A T ks)

/-- Probability of a later public F or accepting hit, or a rejection hit on
a previously read row. A row is read by a public G₂ query or acceptance.
The monitor can continue through collisions at challenge issuance. -/
def residual (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) : ℝ :=
  reference P w u cap A (fun k a => score (encode w) false k a [] ∅)

/-- A rejection uses the complete final-hash input of an earlier challenge
whose prekey row is still unread. Other overlaps do not stop this test. -/
def rejection (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) : ℝ :=
  reference P w u cap A (fun k a => unread k a [] ∅)

omit [Fintype D] [Fintype R] in
private theorem fixed_score (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (b : Finset Bits) (d : b → D) (r : b → R) (f : b → SS) (k : b → K) :
    let T := fixedRows (K := K) b d r f
    (win (view (Figure5DecapGuessROM.assemble b d r k f)
      (markedWith P w (Figure5GameSelected.selectedDec P w) u cap A) ∅)).toReal =
    avg (keyDraw P w u T.G₁) fun ks =>
      score (encode w) true (extend b (fun y => (T.G₂ y).2) k) (trace P w u cap A T ks) [] ∅ := by
  intro T
  rw [assemble_eq]
  unfold markedWith
  rw [view_keys, bind_avg]
  apply congrArg (avg (keyDraw P w u T.G₁))
  funext ks
  let T' := Tables.mk T.G₁ (fun x => ((T.G₂ x).1, extend b (fun y => (T.G₂ y).2) k x)) T.F
  exact view_compile P w same T' ks (A fun i => (ks i).1)
    (Hist.empty : Hist u cap (C × S)) [] ∅ (fun z => z.1)

omit [SelectableType D] [SelectableType (R × K)] in
/-- This is a bound on the rejection event itself in the independent-key
reference game. No bound on public hash queries or extra factor for users. -/
theorem rejection_le (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap qD : ℕ) (A : Attack u PK D R K SS C S)
    (hd : ∀ pp, Within decapsCost (A pp) qD) :
    rejection P w u cap A ≤ charge S K (u*cap) qD := by
  let b := rows P w u cap A
  have cover (d : D) (m : M) (s : S) : w.digest d ++ w.msg m ++ w.salt s ∈ b :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d,m,s),Finset.mem_univ _,rfl⟩))
  unfold rejection reference
  dsimp only
  apply mean_upper
  intro d
  apply mean_upper
  intro r
  apply mean_upper
  intro f
  apply avg_upper _ _ _ (by unfold charge; positivity)
  intro ks
  let T := fixedRows (K := K) b d r f
  have legal : Good b (trace P w u cap A T ks) (u*cap) qD := by
    have h := compile_good P w T.G₁ (fun x => (T.G₂ x).1) T.F ks (A fun i => (ks i).1)
      (Hist.empty : Hist u cap (C × S)) b cover qD (hd _)
    simpa only [trace, Hist.empty, List.length_nil, Finset.sum_const_zero, Nat.sub_zero] using h
  exact unread_bound (u*cap) qD b _ legal (fun y => (T.G₂ y).2)

theorem later_split (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) :
    (win (laterEvent P w u cap A)).toReal ≤ residual P w u cap A + rejection P w u cap A := by
  let b := rows P w u cap A
  apply (average (markedWith P w (Figure5GameSelected.selectedDec P w) u cap A) b
    Finset.subset_union_left).trans
  unfold residual rejection reference
  dsimp only
  rw [← mean_add_pointwise]
  apply mean_le
  intro d
  rw [← mean_add_pointwise]
  apply mean_le
  intro r
  rw [mean_comm, ← mean_add_pointwise]
  apply mean_le
  intro f
  simp_rw [fixed_score P w same u cap A b d r f]
  rw [mean_avg]
  apply avg_split
  intro ks
  rw [← mean_add_pointwise]
  apply mean_le
  intro k
  exact score_le (encode w) binding _ _

/-- The matching-ciphertext charge applies to unread challenge prekeys
in the classical multi-user CCA game. Earlier overlaps and the residual
experiment are accounted for separately. -/
theorem cca (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (same : w.fallback = w.key)
    (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (pair : Figure5G2Tracked.PairSuffix w) (binds : Figure5PriorInputs.Binds w)
    (u cap qG qF qD : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) qG) (hf : ∀ pp, Within publicF (A pp) qF)
    (hd : ∀ pp, Within decapsCost (A pp) qD)
    (ok : probFailure (runROM (indCCA (saltedFO P w) u cap A)) = 0) :
    indAdvantage (runROM (indCCA (saltedFO P w) u cap A)) ok ≤
      bound (u*cap) (qG+qD) (qF+qD) (Fintype.card M) (Fintype.card S) (Fintype.card K) +
        residual P w u cap A + charge S K (u*cap) qD := by
  apply (Figure5EarlierFinal.to_later P w pair binds u cap qG qF qD A hg hf hd ok).trans
  rw [add_assoc]
  exact add_le_add le_rfl ((later_split P w same binding u cap A).trans
    (add_le_add le_rfl (rejection_le P w u cap qD A hd)))

end
end Frodo.Security.Figure5Matching
