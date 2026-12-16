import SecurityProofs.AppendixC.UTwoKeys
import SecurityProofs.Figure5.MatchingWatch
import SecurityProofs.Figure5.ResidualFlow
import SecurityProofs.AppendixC.STEventIND
import SecurityProofs.Shared.NoiseSigned
import SecurityProofs.AppendixC.STBaseIND
import SecurityProofs.AppendixC.STEventTrace
import SecurityProofs.AppendixC.UCCAAverage

/-!
The public interaction yields one adaptive multi-user IND-CPA test. The
challenger supplies fresh encryption coins on every left-or-right call,
independently of the fixed table used for public derivation replies.
-/
namespace Frodo.Security.Figure5ResidualCPA
open Games OracleComp OracleSpec STChallenge STEventIND STBaseIND
open Figure5Matching DeferredSampling
open UCCAAverage (expect mean_expect uniform_mass bind_mass)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 450000

variable {PK SK C M R S K X : Type} {u cap : ℕ}

private def sample (d : ProbComp X) : INDComp Trivial u M C X :=
  (liftM d : PublicComp Trivial X).liftComp (PublicOracles Trivial ++ₒ cpaSpec u M C)

private def ask (i : Fin u) (dummy m : M) : INDComp Trivial u M C C :=
  OracleComp.lift (query (spec:=PublicOracles Trivial ++ₒ cpaSpec u M C) (.inr ()) (i,dummy,m))

section
variable [Fintype R] [Nonempty R]

/-- Ordinary encryption with independent uniform coins. -/
def base (P : ExplicitPKE PK SK C M R) : Games.PKE Trivial PK SK C M :=
  letI := finiteSampler R
  plain (STU.ofFrodo P)

def point (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (b : Bool)
    (a : INDComp Trivial u M C Bool) (h : Counter u cap) : ProbComp Bool :=
  runROM (decision (base P) pub b a h)

section
variable [Fintype M] [Nonempty M]

private theorem point_pure (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (b v : Bool)
    (h : Counter u cap) : point P pub b (pure v) h = pure v := by
  unfold point
  rw [decision_pure, rom_eq, close_pure, pure_bind]

private theorem point_sample (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (b : Bool)
    (d : ProbComp X) (k : X → INDComp Trivial u M C Bool) (h : Counter u cap) :
    point P pub b (sample d >>= k) h = (d >>= fun x => point P pub b (k x) h) := by
  unfold point sample
  rw [decision_sample]
  simp only [rom_eq, close_bind, close_coin, bind_assoc, pure_bind]

private theorem point_ask (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (b : Bool)
    (i : Fin u) (dummy m : M) (k : C → INDComp Trivial u M C Bool) (h : Counter u cap)
    (room : (h.entries i).length < cap) :
    point P pub b (ask i dummy m >>= k) h =
      (Games.uniform R >>= fun r => point P pub b
        (k (P.encrypt (pub i) (if b then m else dummy) r)) (h.record i () room)) := by
  unfold point ask
  rw [decision_challenge _ _ _ _ _ _ _ room]
  simp only [base, plain, STU.ofFrodo,
    Games.PKE.enc, STU.Base.enc, rom_eq, close_bind, close_coin, bind_assoc, pure_bind]
  rfl

end

def branch (P : ExplicitPKE PK SK C M R) (cap : ℕ) (A : (Fin u → PK) → INDComp Trivial u M C Bool)
    (b : Bool) : ProbComp Bool := do
  let ps ← STEventTrace.keys P.keygen u
  let pub := fun i => (ps i).1
  point P pub b (A pub) (Hist.empty : Counter u cap)

theorem closed (P : ExplicitPKE PK SK C M R) (cap : ℕ) (A : (Fin u → PK) → INDComp Trivial u M C Bool) :
    runROM (Games.indCPA (base P) u cap A) = bitGame (branch P cap A) := by
  have kg : (base P).keygen = liftM P.keygen := rfl
  simp only [Games.indCPA, kg, STEventTrace.lift_keys, bitGame, branch, point,
    decision, rom_eq, close_bind, close_coin, close_pure, bind_assoc, pure_bind]

private def Models (p : ProbComp Bool) (r : ℝ) : Prop :=
  probFailure p = 0 ∧ (probOutput p true).toReal = r

private theorem uniform_models [Fintype X] [Nonempty X] {k : X → ProbComp Bool} {f : X → ℝ}
    (h : ∀ x, Models (k x) (f x)) : Models (Games.uniform X >>= k) (mean f) := by
  constructor
  · exact ProbCompLaws.total_bind _ _ (by simp [Games.uniform]) (fun x => (h x).1)
  · rw [uniform_mass]
    exact congrArg mean (funext fun x => (h x).2)

variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]

/-- The test stores the sampled challenge rows and the public derivation
queries. Decapsulation is simulated by re-encryption of public rows. -/
def testAt (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R) (dummy : M) :
    Flow u C S R → Finset Bits → Finset Bits → INDComp Trivial u M C Bool
  | .stop, _, _ => pure false
  | @Flow.draw _ _ _ _ X _ _ next, hid, seen =>
      sample (Games.uniform X) >>= fun v => testAt row enc coins dummy (next v) hid seen
  | .read x next, hid, seen =>
      if x ∈ hid then pure true
      else testAt row enc coins dummy (next (coins x)) hid (insert x seen)
  | .issue i next, hid, seen => do
      let m ← sample (Games.uniform M)
      let s ← sample (Games.uniform S)
      let x := row i m s
      if x ∈ seen ∨ x ∈ hid then pure true else do
        let c ← ask i dummy m
        testAt row enc coins dummy (next (c,s)) (insert x hid) seen
  | .dec i ct next, hid, seen =>
      testAt row enc coins dummy (next (reply row enc coins seen i ct)) hid seen

private theorem point_exact (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK)
    (row : Row u M S) (coins : Bits → R) (dummy : M) (b : Bool)
    (a : Flow u C S R) (hid seen : Finset Bits) (h : Counter u cap)
    (bound : Quota a (fun i => cap - (h.entries i).length)) :
    Models (point P pub b (testAt row (fun i => P.encrypt (pub i)) coins dummy a hid seen) h)
      (trial row (fun i => P.encrypt (pub i)) coins dummy b a hid seen) := by
  induction a generalizing hid seen h with
  | stop => simp [testAt, trial, point_pure, Models]
  | draw _ next ih =>
    rw [testAt, trial, point_sample]
    exact uniform_models fun v => ih v _ _ _ (bound v)
  | read x next ih =>
    rw [testAt, trial]
    split
    · simp [point_pure, Models]
    · exact ih _ _ _ _ (bound _)
  | issue i next ih =>
    obtain ⟨pos, tail⟩ := bound
    have room : (h.entries i).length < cap := Nat.sub_pos_iff_lt.mp pos
    have step : (fun j => if j = i then cap - (h.entries j).length - 1 else
        cap - (h.entries j).length) =
        (fun j => cap - ((h.record i () room).entries j).length) := by
      funext j
      by_cases e : j = i
      · subst j; simp [Nat.sub_sub]
      · simp [e]
    rw [step] at tail
    rw [testAt, trial, point_sample]
    apply uniform_models
    intro m
    rw [point_sample]
    apply uniform_models
    intro s
    dsimp only
    split
    · simp [point_pure, Models]
    · rw [point_ask _ _ _ _ _ _ _ _ room]
      exact uniform_models fun r => ih _ _ _ _ (tail _)
  | dec i ct next ih => exact ih _ _ _ _ (bound _)

def tester (P : ExplicitPKE PK SK C M R) (row : (Fin u → PK) → Row u M S)
    (coins : Bits → R) (dummy : M) (a : (Fin u → PK) → Flow u C S R)
    (pub : Fin u → PK) : INDComp Trivial u M C Bool :=
  testAt (row pub) (fun i => P.encrypt (pub i)) coins dummy (a pub) ∅ ∅

theorem legal (P : ExplicitPKE PK SK C M R) (hk : probFailure P.keygen = 0)
    (cap : ℕ) (row : (Fin u → PK) → Row u M S) (coins : Bits → R) (dummy : M)
    (a : (Fin u → PK) → Flow u C S R) (bounded : ∀ pub, Quota (a pub) (fun _ => cap)) :
    probFailure (runROM (Games.indCPA (base P) u cap (tester P row coins dummy a))) = 0 := by
  rw [closed]
  apply ProbCompLaws.total_bind _ _ (by simp [Games.uniform])
  intro b
  apply ProbCompLaws.total_bind _ _ _ (fun _ => by simp)
  apply ProbCompLaws.total_bind _ _ (UTwoKeys.keys_total _ hk _)
  intro ps
  let pub := fun i => (ps i).1
  exact (point_exact P pub (row pub) coins dummy b (a pub) ∅ ∅
    (Hist.empty : Counter u cap) (bounded pub)).1

variable [Fintype PK] [Fintype SK]

def risk (P : ExplicitPKE PK SK C M R) (row : (Fin u → PK) → Row u M S)
    (coins : Bits → R) (dummy : M) (a : (Fin u → PK) → Flow u C S R) (bit : Bool) : ℝ :=
  expect (STEventTrace.keys P.keygen u) fun ps =>
    let pub := fun i => (ps i).1
    trial (row pub) (fun i => P.encrypt (pub i)) coins dummy bit (a pub) ∅ ∅

omit [Fintype M] [Nonempty M] [Fintype PK] [Fintype SK] in
private theorem normalize (P : ExplicitPKE PK SK C M R) (cap : ℕ)
    (A : (Fin u → PK) → INDComp Trivial u M C Bool)
    (ok : probFailure (runROM (Games.indCPA (base P) u cap A)) = 0) (r : Bool → ℝ)
    (eq : ∀ b, r b = Games.searchAdvantage (branch P cap A b)) :
    |r true - r false| = Games.indAdvantage (runROM (Games.indCPA (base P) u cap A)) ok := by
  have h := ok
  rw [closed] at h
  rw [eq, eq, NoiseSigned.bit_exact _ h, add_sub_cancel_right, Games.indAdvantage_eq, closed]
  unfold NoiseSigned.signed
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The two experiments give the ordinary normalized IND-CPA advantage
after averaging over the key pairs. All challenges share a single bit. -/
theorem gap (P : ExplicitPKE PK SK C M R) (hk : probFailure P.keygen = 0)
    (cap : ℕ) (row : (Fin u → PK) → Row u M S) (coins : Bits → R) (dummy : M)
    (a : (Fin u → PK) → Flow u C S R) (bounded : ∀ pub, Quota (a pub) (fun _ => cap)) :
    |risk P row coins dummy a true - risk P row coins dummy a false| =
      Games.indAdvantage (runROM (Games.indCPA (base P) u cap (tester P row coins dummy a)))
        (legal P hk cap row coins dummy a bounded) := by
  apply normalize P cap _ _ (risk P row coins dummy a)
  intro b
  unfold Games.searchAdvantage branch risk
  rw [bind_mass]
  apply congrArg (expect _)
  funext ps
  let pub := fun i => (ps i).1
  exact (point_exact P pub (row pub) coins dummy b (a pub) ∅ ∅
    (Hist.empty : Counter u cap) (bounded pub)).2.symm

variable [Fintype X] [Nonempty X]

/-- Sample all public-reply tables and private fallback words once.
The same sample governs the complete adaptive interaction. -/
def randomTester (P : ExplicitPKE PK SK C M R) (row : X → (Fin u → PK) → Row u M S)
    (coins : X → Bits → R) (dummy : M) (a : X → (Fin u → PK) → Flow u C S R)
    (pub : Fin u → PK) : INDComp Trivial u M C Bool :=
  sample (Games.uniform X) >>= fun x => tester P (row x) (coins x) dummy (a x) pub

omit [Fintype PK] [Fintype SK] in
theorem random_legal (P : ExplicitPKE PK SK C M R) (hk : probFailure P.keygen = 0)
    (cap : ℕ) (row : X → (Fin u → PK) → Row u M S) (coins : X → Bits → R) (dummy : M)
    (a : X → (Fin u → PK) → Flow u C S R)
    (bounded : ∀ x pub, Quota (a x pub) (fun _ => cap)) :
    probFailure (runROM (Games.indCPA (base P) u cap (randomTester P row coins dummy a))) = 0 := by
  rw [closed]
  apply ProbCompLaws.total_bind _ _ (by simp [Games.uniform])
  intro b
  apply ProbCompLaws.total_bind _ _ _ (fun _ => by simp)
  apply ProbCompLaws.total_bind _ _ (UTwoKeys.keys_total _ hk _)
  intro ps
  let pub := fun i => (ps i).1
  unfold randomTester
  rw [point_sample]
  apply ProbCompLaws.total_bind _ _ (by simp [Games.uniform])
  intro x
  exact (point_exact P pub (row x pub) (coins x) dummy b (a x pub) ∅ ∅
    (Hist.empty : Counter u cap) (bounded x pub)).1

/-- The absolute value is taken after averaging the two branches. This
gives the advantage of a single randomized test with unchanged quotas. -/
theorem random_gap (P : ExplicitPKE PK SK C M R) (hk : probFailure P.keygen = 0)
    (cap : ℕ) (row : X → (Fin u → PK) → Row u M S) (coins : X → Bits → R) (dummy : M)
    (a : X → (Fin u → PK) → Flow u C S R)
    (bounded : ∀ x pub, Quota (a x pub) (fun _ => cap)) :
    |mean (fun x => risk P (row x) (coins x) dummy (a x) true) -
      mean (fun x => risk P (row x) (coins x) dummy (a x) false)| =
      Games.indAdvantage (runROM (Games.indCPA (base P) u cap (randomTester P row coins dummy a)))
        (random_legal P hk cap row coins dummy a bounded) := by
  apply normalize P cap _ _ (fun b => mean (fun x => risk P (row x) (coins x) dummy (a x) b))
  intro b
  unfold Games.searchAdvantage branch risk
  rw [bind_mass, mean_expect]
  apply congrArg (expect _)
  funext ps
  let pub := fun i => (ps i).1
  unfold randomTester
  rw [point_sample, uniform_mass]
  apply congrArg mean
  funext x
  exact (point_exact P pub (row x pub) (coins x) dummy b (a x pub) ∅ ∅
    (Hist.empty : Counter u cap) (bounded x pub)).2.symm

end

open Figure5MatchingWatch (keyDraw)
open Figure5Game (Keys)
open private UTwoKeys.expect_bind UTwoKeys.expect_ret from SecurityProofs.AppendixC.UTwoKeys

private theorem bind_expect [Fintype X] [Fintype Y] (p : ProbComp X) (k : X → ProbComp Y)
    (f : Y → ℝ) : expect (p >>= k) f = expect p (fun x => expect (k x) f) :=
  UTwoKeys.expect_bind p k f

private theorem pure_expect [Fintype X] (x : X) (f : X → ℝ) : expect (pure x) f = f x :=
  UTwoKeys.expect_ret x f

private theorem uniform_expect [Fintype X] [Nonempty X] (f : X → ℝ) :
    expect (Games.uniform X) f = mean f := by
  simp [expect, Games.uniform, mean, probOutput_uniformSelectFinset, Finset.sum_mul,
    div_eq_mul_inv, mul_comm]

/-- Factor the actual key-generation law into base key pairs and an
independent vector of fallback words. The digest remains a function of
each sampled public key, even for repeated public keys. -/
theorem split_keys [Fintype PK] [Fintype SK] [Fintype K] [Nonempty K] [Fintype D]
    (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K) (u : ℕ) (g : Bits → D)
    (f : Keys u PK SK K D → ℝ) :
    expect (keyDraw P w u g) f =
      mean (fun fb : Fin u → K => expect (STEventTrace.keys P.keygen u)
        (fun ps => f (fun i => ((ps i).1, (ps i).2, (ps i).1, fb i, g (w.pk (ps i).1))))) := by
  induction u with
  | zero =>
    simp only [keyDraw, STEventTrace.keys, pure_expect]
    apply Eq.trans (mean_const (X:=Fin 0 → K) (f Fin.elim0)).symm
    apply congrArg mean
    funext fb
    exact congrArg f (funext fun i => i.elim0)
  | succ n ih =>
    rw [keyDraw, STEventTrace.keys, mean_expect]
    simp only [bind_expect, pure_expect, uniform_expect]
    apply congrArg (expect P.keygen)
    funext pair
    obtain ⟨pk,sk⟩ := pair
    let e := Fin.consEquiv (fun _ : Fin (n+1) => K)
    rw [← mean_expect, ← mean_reindex e, mean_prod]
    apply congrArg mean
    funext fb
    rw [ih]
    apply congrArg mean
    funext fbs
    apply congrArg (expect _)
    funext ps
    apply congrArg f
    funext i
    cases i using Fin.cases <;> simp [e]

end
end Frodo.Security.Figure5ResidualCPA
