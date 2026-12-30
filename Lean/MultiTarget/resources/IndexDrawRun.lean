import IndexDraw
import IndexGameEq

/-! The interpreter can generate a fresh oracle cell with fair coins.
The proof works inside the interactive game, including queries that the
challenger refuses. The same replacement applies to private word draws
when the continuation may call the CPA challenger. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed.Draw
open Games OracleComp Figure5Game Figure5ResidualCPA DeferredSampling
open STChallenge (Counter)
open UCCAAverage (uniform_mass)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask
  Figure5ResidualCPA.point_sample Figure5ResidualCPA.point_ask from SecurityProofs.Figure5.ResidualCPA
open private Lazy.ask_full from LazyLaw
variable {O X M C PK SK R : Type} {u cap n d : ℕ}

/-- Generate and decode an oracle cell on each miss and perform no
sampling on a hit. The source's own draws retain their original law. -/
def cacheRun (e : Word n ≃ O) : Lazy.Tree O u M C → Trie O → Result u M C Bool
  | .done v, _ => pure v
  | @Lazy.Tree.draw _ _ _ _ A _ _ k, t =>
      Figure5ResidualCPA.sample (Games.uniform A) >>= fun z => cacheRun e (k z) t
  | .challenge i m l k, t =>
      Figure5ResidualCPA.ask i m l >>= fun c => cacheRun e (k c) t
  | .read x k, t =>
    match (t.fetch x).1 with
    | some y => cacheRun e (k y) t
    | none => Figure5ResidualCPA.sample (Draw.sample e) >>= fun y =>
        cacheRun e (k y) (t.insert x y).1

section
variable [Fintype M] [Nonempty M] [Fintype R] [Nonempty R]

theorem sample_point [Fintype X] [Nonempty X] (P : ExplicitPKE PK SK C M R)
    (pub : Fin u → PK) (bit v : Bool) (h : Counter u cap) (e : Word n ≃ X)
    (k : X → Result u M C Bool) :
    probOutput (point P pub bit (Figure5ResidualCPA.sample (Draw.sample e) >>= k) h) v =
      probOutput (point P pub bit (Figure5ResidualCPA.sample (Games.uniform X) >>= k) h) v := by
  rw [Figure5ResidualCPA.point_sample,Figure5ResidualCPA.point_sample,sample_mass]

variable [Fintype O] [Nonempty O]

theorem cache_mass (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (bit v : Bool)
    (h : Counter u cap) (e : Word n ≃ O) (a : Lazy.Tree O u M C) (t : Trie O) :
    probOutput (point P pub bit (cacheRun e a t) h) v =
      probOutput (point P pub bit (Indexed.run a t) h) v := by
  induction a generalizing h t with
  | done => rfl
  | draw A k ih =>
    simp only [cacheRun,Indexed.run,Figure5ResidualCPA.point_sample,probOutput_bind_eq_tsum,ih]
  | challenge i m l k ih =>
    by_cases room : (h.entries i).length < cap
    · simp only [cacheRun,Indexed.run,Figure5ResidualCPA.point_ask _ _ _ _ _ _ _ _ room,
        probOutput_bind_eq_tsum,ih]
    · simp only [cacheRun,Indexed.run,Lazy.ask_full _ _ _ _ _ _ _ room]
  | read x k ih =>
    rw [cacheRun,Indexed.run]
    cases (t.fetch x).1 with
    | some y => exact ih y h t
    | none =>
      simp only [Figure5ResidualCPA.point_sample]
      rw [sample_mass]
      simp only [probOutput_bind_eq_tsum,ih]

theorem cache_game (P : ExplicitPKE PK SK C M R) (u cap : ℕ)
    (e : Word n ≃ O) (a : (Fin u → PK) → Lazy.Tree O u M C) :
    (evalDist (runROM (indCPA (base P) u cap (fun pub => cacheRun e (a pub) .empty)))).run =
    (evalDist (runROM (indCPA (base P) u cap (fun pub => Indexed.run (a pub) .empty)))).run := by
  rw [closed,closed]
  apply evalDist_ext_probEvent
  intro v
  simp only [STChallenge.bitGame,branch,probOutput_bind_eq_tsum,cache_mass]

end
/-- Refine a feasible execution by counting private draw instructions
and left-or-right requests. An aborted challenge may pay for draws even
when no ciphertext is requested. -/
inductive Tally : {a : Lazy.Tree O u M C} → {t : Trie O} → {s b h r m : ℕ} →
    Path a t s b h r m → ℕ → ℕ → Prop
  | done (v : Bool) (t : Trie O) : Tally (.done v t) 0 0
  | draw {A : Type} [Fintype A] [Nonempty A] {k : A → Lazy.Tree O u M C}
      {t s b h r m d c} (x : A) {p : Path (k x) t s b h r m} :
      Tally p d c → Tally (.draw (k := k) x p) (d+1) c
  | challenge {k : C → Lazy.Tree O u M C} {t s b h r m d c}
      (i : Fin u) (l z : M) (x : C) {p : Path (k x) t s b h r m} :
      Tally p d c → Tally (.challenge (k := k) i l z x p) d (c+1)
  | hit {k : O → Lazy.Tree O u M C} {t : Trie O} {s b h r m d c} (x : Bits) (y : O)
      (cached : (t.fetch x).1 = some y) {p : Path (k y) t s b h r m} :
      Tally p d c → Tally (.hit (k := k) x y cached p) d c
  | miss {k : O → Lazy.Tree O u M C} {t : Trie O} {s b h r m d c} (x : Bits) (y : O)
      (fresh : (t.fetch x).1 = none) {p : Path (k y) (t.insert x y).1 s b h r m} :
      Tally p d c → Tally (.miss (k := k) x y fresh p) d c

variable {a : Lazy.Tree O u M C} {t : Trie O} {s b h r m c : ℕ}

theorem tally (p : Path a t s b h r m) : ∃ d c, Tally p d c := by
  induction p with
  | done v t => exact ⟨_,_,.done v t⟩
  | draw x _ ih =>
    obtain ⟨_,_,w⟩ := ih
    exact ⟨_,_,.draw x w⟩
  | challenge i l z x _ ih =>
    obtain ⟨_,_,w⟩ := ih
    exact ⟨_,_,.challenge i l z x w⟩
  | hit x y e _ ih =>
    obtain ⟨_,_,w⟩ := ih
    exact ⟨_,_,.hit x y e w⟩
  | miss x y e _ ih =>
    obtain ⟨_,_,w⟩ := ih
    exact ⟨_,_,.miss x y e w⟩

theorem Tally.steps {p : Path a t s b h r m} (w : Tally p d c) :
    d + c + h ≤ s := by
  induction w <;> omega

theorem tally_bound [Fintype O] [Fintype C] (z : Counted a t)
    (bound : Lazy.Bound a n) (w : Tally z.path d c) : d+c+z.fresh ≤ n :=
  w.steps.trans (z.bound bound).1

/-- Each challenge whose sampling starts issues at least one draw.
Reserving a full message, salt and key for every draw instruction covers
even a partially sampled challenge. Source randomness itself is separate. -/
theorem total_bound (p : Frodo.KEM.Profile) (std : p.variant = .standard)
    [Fintype C] {pr : Lazy.Tree (Payload p) u M C}
    (z : Counted pr .empty) (bound : Lazy.Bound pr n) (w : Tally z.path d c) :
    total p u z.fresh d ≤ (u+5*n)*(8*p.secBytes) := by
  rw [total_standard p std]
  have := tally_bound z bound w
  exact Nat.mul_le_mul_right _ (by omega)

end
end Frodo.Security.Figure5Matching.Resources.Indexed.Draw
