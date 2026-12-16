import SecurityProofs.Figure5.EarlierFinalGame
import SecurityProofs.Figure5.DecapGuessROM
import Batteries.Tactic.OpenPrivate

/-!
A reference experiment for ordinary final-hash accesses after challenge issuance.

The existing first-overlap game stops when an issuance address is already in
use. For its later-ordinary component we can continue at such issuances: those
paths previously scored zero. Every challenge gets a fresh independent key,
and ordinary reads keep using their original shared oracle. This lets us
average over separate, fixed coins and prekey tables even for adaptive callers.
-/
namespace Frodo.Security.Figure5MatchingWatch
open Games OracleSpec OracleComp DeferredSampling
open Figure5Game Figure5GameROM Figure5CrossReject Figure5EarlierFinal
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 250000
variable {D R K SS X Y : Type} [SelectableType SS]

/-- Keep the full, serialized final inputs of previous challenges.
A later ordinary request for one of those inputs succeeds immediately. -/
def watch (p : Program D R K SS X) : Finset Bits → PublicComp (hashSpec D R K SS) Bool :=
  p.construct' (fun _ _ => pure false) (fun i t _ next hid => match i,t,next with
    | .inl (.inl n),x,k => OracleComp.lift (query (spec:=PublicOracles (hashSpec D R K SS))
        (.inl n) x) >>= fun v => k v hid
    | .inl (.inr .G₁),x,k => hquery .G₁ x >>= fun v => k v hid
    | .inl (.inr .G₂),x,k => hquery .G₂ x >>= fun v => k v hid
    | .inl (.inr .F),x,k =>
        if x ∈ hid then pure true else hquery .F x >>= fun v => k v hid
    | .inr (),x,k => liftM ($ᵗ SS) >>= fun v => k v (insert x hid))
    (fun _ => failure)

def view (T : Tables D R K SS) (p : Program D R K SS X) (hid : Finset Bits) : ProbComp Bool :=
  fixedTable T (watch p hid)

theorem view_pure (T : Tables D R K SS) (x : X) (hid : Finset Bits) :
    view T (pure x) hid = pure false := by
  change fixedTable T (pure false) = _
  exact fixed_pure T _

theorem view_failure (T : Tables D R K SS) (hid : Finset Bits) :
    view T (failure : Program D R K SS X) hid = failure := by
  rfl

theorem view_coin (T : Tables D R K SS) (n : ℕ) (t : Unit)
    (k : Fin (n+1) → Program D R K SS X) (hid : Finset Bits) :
    view T (liftOriginal (OracleComp.lift (query (spec:=PublicOracles (hashSpec D R K SS))
      (.inl n) t)) >>= k) hid =
      (OracleComp.lift (query (spec:=unifSpec) n t) >>= fun v => view T (k v) hid) := by
  change fixedTable T (OracleComp.lift (query (spec:=PublicOracles (hashSpec D R K SS))
    (.inl n) t) >>= fun v => watch (k v) hid) = _
  rw [fixed_bind]
  rfl

theorem view_draw (T : Tables D R K SS) (d : ProbComp Y)
    (k : Y → Program D R K SS X) (hid : Finset Bits) :
    view T (liftOriginal (liftM d) >>= k) hid =
    (d >>= fun v => view T (k v) hid) := by
  induction d using OracleComp.inductionOn with
  | pure => simp [liftOriginal]
  | failure => simp [liftOriginal,view_failure]
  | query_bind n t f ih =>
    change view T ((liftOriginal (OracleComp.lift (query (spec:=PublicOracles
      (hashSpec D R K SS)) (.inl n) t)) >>= fun y => liftOriginal (liftM (f y))) >>= k) hid = _
    rw [bind_assoc,view_coin,bind_assoc]
    exact congrArg _ (funext ih)

theorem view_g1 (T : Tables D R K SS) (a : Bits) (k : D → Program D R K SS X)
    (hid : Finset Bits) :
    view T (liftOriginal (originalQuery .G₁ a) >>= k) hid = view T (k (T.G₁ a)) hid := by
  change fixedTable T (hquery .G₁ a >>= fun v => watch (k v) hid) = _
  rw [fixed_bind,fixed_g1,pure_bind]
  rfl

theorem view_g2 (T : Tables D R K SS) (a : Bits) (k : R × K → Program D R K SS X)
    (hid : Finset Bits) :
    view T (liftOriginal (originalQuery .G₂ a) >>= k) hid = view T (k (T.G₂ a)) hid := by
  change fixedTable T (hquery .G₂ a >>= fun v => watch (k v) hid) = _
  rw [fixed_bind,fixed_g2,pure_bind]
  rfl

theorem view_f (T : Tables D R K SS) (a : Bits) (k : SS → Program D R K SS X)
    (hid : Finset Bits) :
    view T (liftOriginal (originalQuery .F a) >>= k) hid =
      if a ∈ hid then pure true else view T (k (T.F a)) hid := by
  change fixedTable T (if a ∈ hid then pure true else
    hquery .F a >>= fun v => watch (k v) hid) = _
  split
  · exact fixed_pure T _
  · rw [fixed_bind,fixed_f,pure_bind]
    rfl

theorem view_hidden (T : Tables D R K SS) (a : Bits) (k : SS → Program D R K SS X)
    (hid : Finset Bits) :
    view T (Figure5Game.hidden a >>= k) hid =
      (($ᵗ SS) >>= fun v => view T (k v) (insert a hid)) := by
  change fixedTable T (liftM ($ᵗ SS) >>= fun v => watch (k v) (insert a hid)) = _
  rw [fixed_bind,show fixedTable T (liftM ($ᵗ SS)) = ($ᵗ SS) from UChallengeGame.unif_forward _ _]
  rfl

variable {PK SK C M Salt Z : Type}

/-- Key generation and all fallbacks can be drawn independently of the
coins, prekey, and final-hash tables after the digest oracle has been fixed. -/
def keyDraw [Fintype Z] [Nonempty Z] (P : ExplicitPKE PK SK C M R)
    (w : Wire PK C M Salt D K Z) : (u : ℕ) → (Bits → D) → ProbComp (Keys u PK SK Z D)
  | 0, _ => pure Fin.elim0
  | u+1, g => do
    let (pk, sk) ← P.keygen
    let fb ← Games.uniform Z
    let ks ← keyDraw P w u g
    return Fin.cases (pk, sk, pk, fb, g (w.pk pk)) ks

theorem view_keys [DecidableEq C] [Fintype M] [Nonempty M] [Fintype Salt]
    [Nonempty Salt] [Fintype Z] [Nonempty Z] (T : Tables D R K SS)
    (P : ExplicitPKE PK SK C M R) (w : Wire PK C M Salt D K Z) (u : ℕ)
    (k : Keys u PK SK Z D → Program D R K SS X) (hid : Finset Bits) :
    view T (liftOriginal (drawKeys (saltedFO (SS:=SS) P w).keygen u) >>= k) hid =
      (keyDraw P w u T.G₁ >>= fun ks => view T (k ks) hid) := by
  have lb {A B : Type} (a : PublicComp (hashSpec D R K SS) A)
      (b : A → PublicComp (hashSpec D R K SS) B) :
      liftOriginal (a >>= b) = (liftOriginal a >>= fun v => liftOriginal (b v)) := simulateQ_bind ..
  have lp {A : Type} (v : A) :
      liftOriginal (pure v : PublicComp (hashSpec D R K SS) A) = pure v := simulateQ_pure ..
  induction u with
  | zero => simp [drawKeys, keyDraw, liftOriginal]
  | succ u ih =>
    rw [drawKeys, keyDraw]
    rw [lb, bind_assoc]
    unfold saltedFO
    dsimp only
    rw [lb, bind_assoc, view_draw]
    simp only [bind_assoc,pure_bind]
    congr 1
    funext pair
    obtain ⟨pk,sk⟩ := pair
    have hg (a : Bits) : (hquery .G₁ a : PublicComp (hashSpec D R K SS) D) =
        originalQuery .G₁ a := rfl
    dsimp only
    rw [lb, bind_assoc, view_draw]
    congr 1
    funext fb
    unfold sfoKeyAt
    rw [lb, bind_assoc, hg, view_g1, lp, pure_bind, lb, bind_assoc]
    exact ih (fun ks => k (Fin.cases (pk,sk,pk,fb,T.G₁ (w.pk pk)) ks))

private theorem draw_le (d : ProbComp Y) (f g : Y → ProbComp Bool)
    (h : ∀ v, win (f v) ≤ win (g v)) : win (d >>= f) ≤ win (d >>= g) := by
  simp only [win,probOutput_bind_eq_tsum]
  exact tsum_le_tsum fun v => mul_le_mul_left' (h v) _

variable [SelectableType D] [SelectableType (R × K)]

private theorem close_draw (c : (hashSpec D R K SS).QueryCache) (d : ProbComp Y)
    (k : Y → PublicComp (hashSpec D R K SS) Bool) :
    JointROM.close c (liftM d >>= k) = (d >>= fun y => JointROM.close c (k y)) := by
  induction d using OracleComp.inductionOn with
  | pure => simp
  | failure => simp [JointROM.close,StateT.run'_eq]
  | query_bind n x f ih =>
    change JointROM.close c ((liftM (query (spec:=PublicOracles
      (hashSpec D R K SS)) (.inl n) x) >>= fun y => liftM (f y)) >>= k) = _
    rw [bind_assoc,JointROM.private_step,bind_assoc]
    exact congrArg _ (funext ih)

open private Figure5GameROM.g1update Figure5GameROM.f1update Figure5GameROM.g2update
  Figure5GameROM.f2update Figure5GameROM.gfupdate Figure5GameROM.ffupdate
  from SecurityProofs.Figure5.GameROM

/-- The official later-event observer can lose a success by aborting on an
earlier overlap. It cannot gain one. The inequality holds from every cache. -/
theorem observe_le (p : Program D R K SS X) (c : (hashSpec D R K SS).QueryCache)
    (hid : Finset Bits) :
    win (observe later p (gPart c) (fPart c) hid) ≤ win (JointROM.close c (watch p hid)) := by
  induction p using OracleComp.inductionOn generalizing c hid with
  | pure | failure => change win (pure false) ≤ _; simp [win]
  | query_bind i a k ih =>
    rw [observe_query]
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | ⟨⟩
    · change _ ≤ win (JointROM.close c (liftM (query
        (spec:=PublicOracles (hashSpec D R K SS)) (.inl n) a) >>= fun y => watch (k y) hid))
      rw [JointROM.private_step]
      exact draw_le _ _ _ (fun v => ih v c hid)
    · change _ ≤ win (JointROM.close c (liftM (query
          (spec:=PublicOracles (hashSpec D R K SS)) (.inr .G₁) a) >>= fun y => watch (k y) hid))
      simp only [advance, show (gPart c) .G₁ a = c .G₁ a from rfl]
      cases ha : c .G₁ a with
      | some v => rw [JointROM.hit_step c _ _ _ ha]; exact ih v c hid
      | none =>
        rw [JointROM.miss_step c _ _ ha]
        apply draw_le
        intro v
        simpa only [Figure5GameROM.g1update, Figure5GameROM.f1update] using ih v (c.cacheQuery .G₁ a v) hid
    · change _ ≤ win (JointROM.close c (liftM (query
          (spec:=PublicOracles (hashSpec D R K SS)) (.inr .G₂) a) >>= fun y => watch (k y) hid))
      simp only [advance, show (gPart c) .G₂ a = c .G₂ a from rfl]
      cases ha : c .G₂ a with
      | some v => rw [JointROM.hit_step c _ _ _ ha]; exact ih v c hid
      | none =>
        rw [JointROM.miss_step c _ _ ha]
        apply draw_le
        intro v
        simpa only [Figure5GameROM.g2update, Figure5GameROM.f2update] using ih v (c.cacheQuery .G₂ a v) hid
    · change Bits at a
      change _ ≤
        win (JointROM.close c (if a ∈ hid then pure true else
          liftM (query (spec:=PublicOracles (hashSpec D R K SS)) (.inr .F) a)
          >>= fun y => watch (k y) hid))
      simp only [advance, later, show (fPart c) () a = c .F a from rfl]
      split
      · simp [JointROM.close]
      · cases ha : c .F a with
        | some v => rw [JointROM.hit_step c _ _ _ ha]; exact ih v c hid
        | none =>
          rw [JointROM.miss_step c _ _ ha]
          apply draw_le
          intro v
          simpa only [Figure5GameROM.gfupdate, Figure5GameROM.ffupdate] using ih v (c.cacheQuery .F a v) hid
    · change Bits at a
      change win (if a ∈ hid then pure false else if ((fPart c) () a).isSome then pure false else
        ($ᵗ SS) >>= fun v => observe later (k v) (gPart c) (fPart c) (insert a hid)) ≤
          win (JointROM.close c (liftM ($ᵗ SS) >>= fun v => watch (k v) (insert a hid)))
      rw [close_draw]
      split
      · simp [win]
      · split
        · simp [win]
        · exact draw_le _ _ _ (fun v => ih v c (insert a hid))

variable [Fintype D] [Fintype R] [Fintype K] [Fintype SS]
  [Nonempty D] [Nonempty R] [Nonempty K] [Nonempty SS]

/-- The same finite cover works in all four averages. Only the prekey table
needs to be hidden for the matching-ciphertext argument. -/
theorem average (p : Program D R K SS X) (s : Finset Bits)
    (hp : Figure5DecapGuessROM.support (watch p ∅) ⊆ s) :
    (win (observe later p ∅ ∅ ∅)).toReal ≤
      mean (fun d : s → D => mean (fun r : s → R => mean (fun k : s → K =>
        mean (fun f : s → SS => (win (view (Figure5DecapGuessROM.assemble s d r k f) p ∅)).toReal)))) := by
  have ep : gPart (∅ : (hashSpec D R K SS).QueryCache) = ∅ := by funext i x; cases i <;> rfl
  have ef : fPart (∅ : (hashSpec D R K SS).QueryCache) = ∅ := by funext i x; cases i; rfl
  have h := observe_le p ∅ ∅
  rw [ep, ef] at h
  exact (ENNReal.toReal_mono probOutput_ne_top h).trans_eq
    (Figure5DecapGuessROM.average (watch p ∅) s hp true)

end
end Frodo.Security.Figure5MatchingWatch
