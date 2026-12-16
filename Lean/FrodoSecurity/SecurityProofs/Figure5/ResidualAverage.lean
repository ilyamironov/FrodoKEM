import SecurityProofs.Figure5.ResidualFixed
import SecurityProofs.Figure5.ResidualReference
import SecurityProofs.Figure5.ResidualCover
import SecurityProofs.Figure5.ResidualNumbers
import SecurityProofs.Figure5.ResidualDigest

/-! Bind the two fixed-key comparisons to the actual key and oracle laws. -/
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

section
variable [Fintype PK] [Fintype SK]

/-- Duplicate serialized public keys, before applying the digest oracle. -/
def duplicate (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K) (u : ℕ) : ℝ :=
  expect (STEventTrace.keys P.keygen u) fun ps => collision (fun i => w.pk (ps i).1)

variable [Fintype M] [Fintype R]

/-- Average over key generation after maximizing over users and plaintexts. -/
def meanFailure (P : ExplicitPKE PK SK C M R) (u : ℕ) : ℝ :=
  expect (STEventTrace.keys P.keygen u) (fun ps => failureRate P ps)

/-- Expected largest single ciphertext probability, over users and plaintexts. -/
def meanSpread [Fintype C] [DecidableEq C] (P : ExplicitPKE PK SK C M R) (u : ℕ) : ℝ :=
  expect (STEventTrace.keys P.keygen u) (fun ps => spreadRate P ps)
end

private theorem combine {b : Finset Bits}
    [Fintype D] [Nonempty D] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
    [Fintype R] [Nonempty R] (F G H : Tape u b D R SS K → ℝ) (L : (b → D) → ℝ)
    (a e z : ℝ)
    (first : ∀ d r f y, mean (fun k => F (d,r,f,y,k)) ≤ mean (fun k => G (d,r,f,y,k)) + a)
    (second : ∀ d f y k, mean (fun r => G (d,r,f,y,k)) ≤ mean (fun r => H (d,r,f,y,k)) + e + L d)
    (last : mean L ≤ z) :
    mean F ≤ mean H + a + e + z := by
  have step (d : b → D) :
      mean (fun v => F (d,v)) ≤ mean (fun v => H (d,v)) + a + e + L d := by
    have one : mean (fun v => F (d,v)) ≤ mean (fun v => G (d,v)) + a := by
      simp only [mean_prod]
      rw [← mean_add_const]
      apply mean_le; intro r
      rw [← mean_add_const]
      apply mean_le; intro f
      rw [← mean_add_const]
      exact mean_le _ _ (first d r f)
    have two : mean (fun v => G (d,v)) ≤ mean (fun v => H (d,v)) + e + L d := by
      rw [mean_prod,mean_prod (fun v => H (d,v)),mean_comm,mean_comm (fun r v => H (d,r,v))]
      rw [← mean_add_const, ← mean_add_const]
      apply mean_le
      rintro ⟨f,y,k⟩
      exact second d f y k
    exact one.trans ((add_le_add two (le_refl a)).trans_eq (by ring))
  apply le_trans _ (add_le_add (le_refl _) last)
  rw [mean_prod F,mean_prod H,← mean_add_const,← mean_add_const,← mean_add_pointwise]
  exact mean_le _ _ step

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS]
variable [Fintype D] [Nonempty D] {b : Finset Bits}

def control (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K) (cap : ℕ)
    (A : Attack u PK D R K SS C S) (x : Tape u b D R SS K) (pub : Fin u → PK) :=
  controller P w cap A (digestAt x) (keyAt x) (finalAt x) x.2.2.2.1 pub

def testScore (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K) (cap : ℕ)
    (A : Attack u PK D R K SS C S) (dummy : M) (bit : Bool)
    (x : Tape u b D R SS K) (ps : Pairs u PK SK) : ℝ :=
  let pub := fun i => (ps i).1
  trial (tagged w (digestAt x) pub) (fun i => P.encrypt (pub i)) (coinsAt x) dummy bit
    (control P w cap A x pub) ∅ ∅

variable [Fintype C] [SelectableType D] [SelectableType (R × K)] [SelectableType SS]

omit [SelectableType D] [SelectableType (R × K)] in
private theorem byKeys (full : Bool) (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d)
    (ps : Pairs u PK SK) (hp : probOutput (STEventTrace.keys P.keygen u) ps ≠ 0) :
    let b := rows P w u cap A
    mean (fun x : Tape u b D R SS K => score (encode w) full (keyAt x) (build P w u cap A x ps) [] ∅) ≤
      mean (fun x : Tape u b D R SS K => testScore P w cap A dummy true x ps) +
        charge S K (u*cap) (f+d) + ((g:ℝ)*failureRate P ps + (d:ℝ)*spreadRate P ps) +
        (collision (fun i => w.pk (ps i).1) + (u.choose 2 : ℝ) / Fintype.card D) := by
  intro b
  let pub := fun i => (ps i).1
  have cover (a : D) (m : M) (s : S) : w.digest a ++ w.msg m ++ w.salt s ∈ b :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,m,s),Finset.mem_univ _,rfl⟩))
  apply combine _ (fun x => readRisk (keyAt x) (build P w u cap A x ps) ∅ ∅) _
    (fun t => collision (fun i => extend b (defaultD D) t (w.pk (pub i))))
  · intro t r z fb
    exact keys_bound full P w binding cap A f d hf hd b cover
      (fun _ => (Classical.choice (inferInstance : Nonempty (R × K))).2)
      (extend b (defaultD D) t) (extend b (defaultR R K) r) (extend b (defaultD SS) z) fb ps
  · intro t z fb k
    exact coins_bound P w rowsInj dummy cap A g d hg hd b cover (defaultR R K)
      (extend b (defaultD D) t) (extend b (fun _ => (Classical.choice (inferInstance : Nonempty (R × K))).2) k)
      (extend b (defaultD SS) z) fb ps
  · have h := digest_bound _ b (rows_cover_keys P w u cap A ps hp) (defaultD D)
    refine le_trans ?_ (h.trans ?_)
    · apply mean_le; intro t
      unfold collision pub
      split_ifs <;> exact le_rfl
    · apply add_le_add _ le_rfl
      unfold collision
      split_ifs <;> exact le_rfl

section
variable {X : Type} [Fintype X]

private theorem exp_add (p : ProbComp X) (f g : X → ℝ) :
    expect p (fun x => f x + g x) = expect p f + expect p g := by
  simp only [expect,mul_add,Finset.sum_add_distrib]

private theorem exp_scale (p : ProbComp X) (r : ℝ) (f : X → ℝ) :
    expect p (fun x => r * f x) = r * expect p f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem exp_mono (p : ProbComp X) (f g : X → ℝ)
    (h : ∀ x, probOutput p x ≠ 0 → f x ≤ g x) : expect p f ≤ expect p g := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : probOutput p x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg

end

variable [Fintype PK] [Fintype SK]

def monitored (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (dummy : M) (bit : Bool) : ℝ :=
  let b := rows P w u cap A
  mean fun x : Tape u b D R SS K =>
    Figure5ResidualCPA.risk P (tagged w (digestAt x)) (coinsAt x) dummy (control P w cap A x) bit

omit [SelectableType D] [SelectableType (R × K)] in
/-- The cost of replacing real reads by a secret-key-free CPA test is
linear in the *public* derivation cap and the decapsulation cap. -/
theorem real_bound (full : Bool) (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (hk : probFailure P.keygen = 0)
    (dummy : M) (binding : ∀ a v c z, encode w a v = encode w c z → a = c ∧ v = z)
    (rowsInj : RowBinding w)
    (u cap g f d : ℕ) (A : Attack u PK D R K SS C S)
    (hg : ∀ pp, Within publicG₂ (A pp) g) (hf : ∀ pp, Within publicF (A pp) f)
    (hd : ∀ pp, Within decapsCost (A pp) d) :
    reference P w u cap A (fun k a => score (encode w) full k a [] ∅) ≤
      monitored P w u cap A dummy true + charge S K (u*cap) (f+d) +
        ((g:ℝ)*meanFailure P u + (d:ℝ)*meanSpread P u) +
        (duplicate P w u + (u.choose 2 : ℝ) / Fintype.card D) := by
  let p := STEventTrace.keys P.keygen u
  let b := rows P w u cap A
  have total : probFailure p = 0 := UTwoKeys.keys_total _ hk _
  let F (ps : Pairs u PK SK) := mean (fun x : Tape u b D R SS K =>
    testScore P w cap A dummy true x ps) + charge S K (u*cap) (f+d) +
    ((g:ℝ)*failureRate P ps + (d:ℝ)*spreadRate P ps) +
    (collision (fun i => w.pk (ps i).1) + (u.choose 2 : ℝ) / Fintype.card D)
  rw [reference_eq]
  rw [mean_expect]
  apply le_trans (b := expect p F)
  · exact exp_mono p _ _ fun ps hp => byKeys full P w dummy binding rowsInj u cap g f d A hg hf hd ps hp
  · unfold F
    simp only [exp_add, exp_scale, expect_const p total]
    rw [← mean_expect]
    exact le_rfl

end
end Frodo.Security.Figure5Matching
