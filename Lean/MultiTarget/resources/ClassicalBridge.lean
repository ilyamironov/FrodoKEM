import Classical
import SecurityProofs.Figure5.ResidualCCA
import SecurityProofs.Figure5.DecodeRow

/-!
# Erasing the metered classical test

The theorem concerns the exact control tree of the public experiment.
No changes to the game, tape, or choice of a valid re-encryption are needed.
-/
namespace Frodo.Security.Figure5Matching.Resources
open Games OracleComp OracleSpec Figure5Game
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5ResidualCPA (testAt randomTester tester)
open STChallenge (INDComp)
open USimulation (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask from SecurityProofs.Figure5.ResidualCPA

variable {u cap : ℕ} {PK SK M S R C K SS D X : Type}

structure Draw (X : Type) where
  finite : Fintype X
  possible : Nonempty X

def uniformData (Y : Type) [Fintype Y] [Nonempty Y] : Draw Y := ⟨inferInstance, inferInstance⟩

abbrev Result (u : ℕ) (M C : Type) := INDComp STBaseIND.Trivial u M C

def cpa : Interface Draw u M C (Result u M C Bool) where
  out := pure
  sample Y d k :=
    letI := d.finite
    letI := d.possible
    Figure5ResidualCPA.sample (Games.uniform Y) >>= k
  ask i m n k := Figure5ResidualCPA.ask i m n >>= k

def lower : Flow u C S R → Control Draw u C S R
  | .stop => .stop
  | @Flow.draw _ _ _ _ Y fy ny k => .draw Y ⟨fy,ny⟩ (fun x => lower (k x))
  | .read key k => .read key (fun r => lower (k r))
  | .issue i k => .issue i (fun ct => lower (k ct))
  | .dec i ct k => .dec i ct (fun a => lower (k a))

/-- Deterministic work in publicFlowStep, including source requests that
disappear from Flow. One prekey or fallback access and one final hash
access suffice in the last case. -/
def requestFee (p : Prices) (cap : ℕ) : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit) → ℕ
  | .inl (.inl _) => p.dispatch
  | .inl (.inr _) => p.dispatch + p.lookup
  | .inr (.inl ()) => p.dispatch + p.append
  | .inr (.inr ()) => p.dispatch + cap * p.compareCipher + 2 * p.lookup

theorem replay_fee (p : Prices) (h : Hist u cap (C × S)) (i : Fin u) :
    p.dispatch + (h.entries i).length * p.compareCipher + 2 * p.lookup ≤
      requestFee p cap (.inr (.inr ())) := by
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (h.bounded i)) _) _

private theorem request_fee_le (p : Prices) (cap : ℕ)
    (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) :
    requestFee p cap i ≤ p.controller + decapsCost i * p.replay cap := by
  rcases i with (_ | _) | (⟨⟩ | ⟨⟩) <;>
    simp only [requestFee,decapsCost,Prices.controller,Prices.replay,zero_mul,one_mul] <;> omega

theorem controller_bound (p : Prices) (cap : ℕ)
    (A : OracleComp (Source u D R K SS C S) X)
    (a d : ℕ) (hs : Within (fun _ => 1) A a) (hd : Within decapsCost A d) :
    Within (requestFee p cap) A (p.controlTime cap a d) := by
  induction A using OracleComp.inductionOn generalizing a d with
  | pure | failure => trivial
  | query_bind i t f ih =>
    obtain ⟨ha,ta⟩ := hs
    obtain ⟨hb,tb⟩ := hd
    have cost := request_fee_le p cap i
    have spent :
        p.controlTime cap (a-1) (d-decapsCost i) + requestFee p cap i ≤ p.controlTime cap a d := by
      unfold Prices.controlTime
      have more := congrArg (fun n => n * p.controller) (Nat.sub_add_cancel ha)
      have last := congrArg (fun n => n * p.replay cap) (Nat.sub_add_cancel hb)
      dsimp only at more last
      rw [Nat.add_mul,one_mul] at more
      rw [Nat.add_mul] at last
      omega
    exact ⟨by omega,fun y => Within.mono (ih y _ _ (ta y) (tb y)) (Nat.le_sub_of_add_le spent)⟩

variable [DecidableEq C] [DecidableEq S]

omit [DecidableEq S] in
theorem respond_eq (v : Instance Draw u M C S R) (ok : v.Lawful)
    (s : List Key) (i : Fin u) (ct : C × S) :
    v.respond s i ct = reply v.row v.enc v.coins s.toFinset i ct := by
  have eq : (fun m => m ∈ v.candidates s i ct) =
      (fun m => v.row i m ct.2 ∈ s.toFinset ∧
        ct.1 = v.enc i m (v.coins (v.row i m ct.2))) := by
    funext m
    exact propext (by rw [List.mem_toFinset, v.candidates_iff ok])
  rw [Instance.respond,eq]
  rfl

omit [DecidableEq S] in
theorem erase_meter (v : Instance Draw u M C S R) (ok : v.Lawful)
    (p : Prices) (b : Limits) (x : Flow u C S R) (h s : List Key) :
    letI := v.messages.finite
    letI := v.messages.possible
    letI := v.salts.finite
    letI := v.salts.possible
    erase cpa (meter v p b (lower x) h s) =
      testAt v.row v.enc v.coins v.dummy x h.toFinset s.toFinset := by
  induction x generalizing h s with
  | stop => rfl
  | draw Y k ih =>
    simp only [lower,meter,erase,testAt,cpa]
    exact congrArg (fun f => Figure5ResidualCPA.sample (Games.uniform Y) >>= f) (funext fun y => ih y h s)
  | read key k ih =>
    simp only [lower,meter,erase,testAt,List.mem_toFinset]
    split
    · rfl
    simpa only [List.toFinset_cons] using ih (v.coins key) h (key::s)
  | issue i k ih =>
    simp only [lower,meter,erase,testAt,cpa,List.mem_toFinset]
    congr 1
    funext m
    congr 1
    funext t
    split
    · rfl
    simp only [erase]
    congr 1
    funext c
    simpa only [List.toFinset_cons,cpa] using ih (c,t) (v.row i m t :: h) s
  | dec i ct k ih =>
    simp only [lower,meter,erase,testAt,respond_eq v ok,ih]

/-- The old public query caps do not include private draws. -/
def Draws : Flow u C S R → ℕ → Prop
  | .stop, _ => True
  | @Flow.draw _ _ _ _ _ _ _ k, a => 0 < a ∧ ∀ x, Draws (k x) (a-1)
  | .read _ k, a => ∀ x, Draws (k x) a
  | .issue _ k, a => ∀ x, Draws (k x) a
  | .dec _ _ k, a => ∀ x, Draws (k x) a

omit [DecidableEq C] [DecidableEq S] in
theorem lower_fits (x : Flow u C S R) (n g d a : ℕ)
    (fit : Figure5Matching.Fits x n g d) (draws : Draws x a) :
    Fits (lower x) n g d a := by
  induction x generalizing n g d a with
  | stop => trivial
  | draw Y k ih =>
    obtain ⟨pos,rest⟩ := draws
    exact ⟨pos, fun v => ih v _ _ _ _ (fit v) (rest v)⟩
  | read _ k ih | issue _ k ih | dec _ _ k ih =>
    obtain ⟨pos,rest⟩ := fit
    exact ⟨pos, fun v => ih v _ _ _ _ (rest v) (draws v)⟩

open Figure5Profile Figure5DecodeRow
open Frodo.KEM (Profile)

def parseRow (p : Profile) (d : Field p) (s : Salt p) (raw : Key) : Option (Field p) := do
  let (dg,m,salt) ← decode p raw
  if dg = d ∧ salt = s then some m else none

theorem parseRow_ok (p : Profile) (d : Field p) (s : Salt p) (raw : Key) (m : Field p) :
    parseRow p d s raw = some m ↔ raw = Figure5Public.addr (wire p) m s d := by
  rw [← decode_eq_some_iff]
  cases h : decode p raw with
  | none => simp [parseRow,h]
  | some v =>
    obtain ⟨d',m',s'⟩ := v
    by_cases eq : d' = d ∧ s' = s
    · obtain ⟨rfl,rfl⟩ := eq
      simp [parseRow,h]
    · simp [parseRow,h,eq]
      aesop

variable [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]

omit [Fintype S] [Nonempty S] in
/-- A successful challenge adds a draw of a random key. A private draw
in the attacker and a successful challenge are distinct source steps. -/
theorem controller_draws (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (k : Bits → K) (finalHash : Bits → SS)
    (pub : Fin u → PK) (fb : Fin u → K) (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (a : ℕ) (hs : Within (fun _ => 1) A a) :
    Draws (publicFlow P w digest k finalHash pub fb A h) a := by
  induction A using OracleComp.inductionOn generalizing h a with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [publicFlow_query]
    obtain ⟨step,rest⟩ := hs
    have more := fun y => ih y h a (Within.mono (rest y) (Nat.sub_le _ _))
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · exact ⟨step,fun v => ih v h (a-1) (rest v)⟩
    · exact more (digest t)
    · exact fun r => more (r,k t)
    · exact more (finalHash t)
    · simp only [publicFlowStep]
      split
      next room =>
        exact fun ct => ⟨step,fun z => ih (ct,z) (h.record t ct room) (a-1) (rest _)⟩
      next => trivial
    · obtain ⟨j,ct⟩ := t
      simp only [publicFlowStep]
      split
      · exact more none
      · exact fun answer => more (some (finalHash (encode w ct (answer.elim (fb j) k))))

variable [Fintype M] [Nonempty M] [Fintype R] [Nonempty R]
  [Fintype D] [Nonempty D] [Fintype K] [Nonempty K]

def limits (u cap g d steps : ℕ) (b : Finset Bits) : Limits :=
  ⟨u,cap,g,d,steps,b.card⟩

def eventScript (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits)
    (parse : D → S → Key → Option M) (p : Prices) (g d steps : ℕ)
    (pub : Fin u → PK) : Script Draw u M C :=
  prepare p (limits u cap g d steps b) (uniformData (Tape u b D R SS K))
    (fun x =>
      { row := tagged w (digestAt x) pub
        parse := fun i => parse (digestAt x (w.pk (pub i)))
        enc := fun i => P.encrypt (pub i)
        coins := coinsAt x
        dummy := dummy
        messages := uniformData M
        salts := uniformData S })
    (fun x => lower (control P w cap A x pub))

/-- Erasure includes the outer draw of the exact finite tape. Time and
space refer to the same script, for all keys and all replies. -/
theorem event_resources (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits)
    (parse : D → S → Key → Option M)
    (ok : ∀ dig s raw m, parse dig s raw = some m ↔ raw = Figure5Public.addr w m s dig)
    (p : Prices) (g d steps : ℕ)
    (hg : ∀ pub, Within publicG₂ (A pub) g)
    (hd : ∀ pub, Within decapsCost (A pub) d)
    (hs : ∀ pub, Within (fun _ => 1) (A pub) steps)
    (pub : Fin u → PK) :
    let code := eventScript P w dummy u cap A b parse p g d steps pub
    let lim := limits u cap g d steps b
    erase cpa code = eventTestAt P w dummy u cap A b pub ∧
      Within (requestFee p cap) (A pub) (p.controlTime cap steps d) ∧
      Safe code (p.time lim) (p.space lim) (u*cap) (d*g) := by
  intro code lim
  constructor
  · let v : Tape u b D R SS K → Instance Draw u M C S R := fun x =>
      ⟨tagged w (digestAt x) pub,fun i => parse (digestAt x (w.pk (pub i))),
       fun i => P.encrypt (pub i),coinsAt x,dummy,uniformData M,uniformData S⟩
    change (Figure5ResidualCPA.sample (Games.uniform (Tape u b D R SS K)) >>= fun x =>
      erase cpa (meter (v x) p lim (lower (control P w cap A x pub)) [] [])) = _
    unfold eventTestAt randomTester
    congr 1
    funext x
    have parse_ok : (v x).Lawful := fun i s raw m => ok _ s raw m
    exact erase_meter (v x) parse_ok p lim (control P w cap A x pub) [] []
  · refine ⟨controller_bound p cap (A pub) steps d (hs pub) (hd pub), ?_⟩
    apply safe_prepare
    intro x
    refine lower_fits _ _ _ _ _
      (controller_fits P w cap A (digestAt x) (keyAt x) (finalAt x) x.2.2.2.1 pub g d hg hd) ?_
    exact controller_draws P w (digestAt x) (keyAt x) (finalAt x) pub x.2.2.2.1
      (A pub) (Hist.empty : Hist u cap (C × S)) steps (hs pub)

end
end Frodo.Security.Figure5Matching.Resources
