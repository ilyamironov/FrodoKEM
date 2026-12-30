import Std
import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.Lex

/-!
# Classical Figure 5 simulation

The streaming test keeps two logs. Duplicate reads can stay in the read
log. One scan retains the least address that passes re-encryption. ClassicalBridge proves erasure to the CPA test.
-/
namespace Frodo.Security.Figure5Matching.Resources

abbrev Key := List Bool

/-- Worst-case prices in one machine model. Include lengths, links and
indices in slot sizes. Scratch includes counters and simultaneous temporary
registers of the primitives. Source costs include its local computation and
direct T access. Setup includes input handling and preparing the tape domain.
Tape cell charges include sampling and storing all four columns. -/
structure Prices where
  sourceTime : Nat
  sourceSpace : Nat
  setupTime : Nat
  setupSpace : Nat
  scratch : Nat
  tapeCellTime : Nat
  tapeCellSpace : Nat
  fallbackTime : Nat
  fallbackSpace : Nat
  dispatch : Nat
  lookup : Nat
  draw : Nat
  challengeDraw : Nat
  makeRow : Nat
  compareRow : Nat
  compareCipher : Nat
  append : Nat
  parse : Nat
  encrypt : Nat
  leftRight : Nat
  rowSpace : Nat
  cipherSpace : Nat
  messageSpace : Nat

/-- Steps include all private draws, G₁, F, refused decapsulations and
excess challenge attempts. Cover counts addresses in the sampled tape. -/
structure Limits where
  users : Nat
  cap : Nat
  reads : Nat
  decaps : Nat
  steps : Nat
  cover : Nat

def Limits.slots (b : Limits) := b.users * b.cap

namespace Prices
variable (p : Prices)

/-- Dispatch includes handoff, indexing, encoding, counter maintenance
and return. A decapsulation may cost one additional table lookup after
the replay scan. -/
def controller := p.dispatch + p.lookup + p.append

def replay (cap : Nat) := cap * p.compareCipher + p.lookup

def controlTime (cap steps d : Nat) := steps * p.controller + d * p.replay cap

def fixed (b : Limits) :=
  p.sourceTime + p.setupTime + p.dispatch +
    b.cover * p.tapeCellTime + b.users * p.fallbackTime + p.controlTime b.cap b.steps b.decaps

def staticSpace (b : Limits) :=
  p.sourceSpace + p.setupSpace + p.scratch + b.cover * p.tapeCellSpace +
    b.users * p.fallbackSpace + b.slots * p.cipherSpace

def readTime (h : Nat) := h * p.compareRow + p.lookup + p.append

def issueTime (h s : Nat) :=
  p.challengeDraw + p.makeRow + (h+s) * p.compareRow + p.append + p.leftRight

/-- An iteration tests the ciphertext, encodes a matching address and
compares it to the running minimum. The update is charged as an append. -/
def perCandidate :=
  p.parse + p.lookup + p.encrypt + p.compareCipher + p.append + p.makeRow + p.compareRow

/-- The final row charge covers returning the selected address. -/
def decTime (s : Nat) := s * p.perCandidate + p.makeRow

def logs (h s : Nat) := (h+s) * p.rowSpace + s * p.messageSpace

def remaining (b : Limits) (n g d a : Nat) :=
  n * p.issueTime b.slots b.reads + g * p.readTime b.slots +
    d * p.decTime b.reads + a * p.draw

/-- A source request gives at most one private or challenge-key draw. -/
def time (b : Limits) :=
  p.fixed b + p.remaining b b.slots b.reads b.decaps b.steps

def space (b : Limits) := p.staticSpace b + p.logs b.slots b.reads

end Prices

/-- D X carries the data for a uniform sample of type X. -/
inductive Script (D : Type → Type) (u : Nat) (M C : Type) : Type 1 where
  | done (out : Bool)
  | pay (work live attempts : Nat) (next : Script D u M C)
  | sample (X : Type) (data : D X) (next : X → Script D u M C)
  | ask (i : Fin u) (m₀ m₁ : M) (next : C → Script D u M C)

variable {D : Type → Type} {u : Nat} {M C R S X : Type}

/-- Every possible sample and left-or-right reply must fit. Work, CPA
queries and re-encryption attempts add in sequence. Live storage peaks. -/
def Safe : Script D u M C → Nat → Nat → Nat → Nat → Prop
  | .done _, _, _, _, _ => True
  | .pay t s e next, T, B, L, E =>
      t ≤ T ∧ s ≤ B ∧ e ≤ E ∧ Safe next (T-t) B L (E-e)
  | .sample _ _ next, T, B, L, E => ∀ x, Safe (next x) T B L E
  | .ask _ _ _ next, T, B, L, E => 0 < L ∧ ∀ y, Safe (next y) T B (L-1) E

structure Interface (D : Type → Type) (u : Nat) (M C : Type) (V : Type _) where
  out : Bool → V
  sample : (X : Type) → D X → (X → V) → V
  ask : Fin u → M → M → (C → V) → V

def erase {V : Type _} (I : Interface D u M C V) : Script D u M C → V
  | .done b => I.out b
  | .pay _ _ _ k => erase I k
  | .sample X d k => I.sample X d fun x => erase I (k x)
  | .ask i m n k => I.ask i m n fun c => erase I (k c)

/-- Public control tree after folding deterministic transitions. -/
inductive Control (D : Type → Type) (u : Nat) (C S R : Type) : Type 1 where
  | stop
  | draw (X : Type) (data : D X) (next : X → Control D u C S R)
  | read (x : Key) (next : R → Control D u C S R)
  | issue (i : Fin u) (next : C × S → Control D u C S R)
  | dec (i : Fin u) (ct : C × S) (next : Option Key → Control D u C S R)

def Fits : Control D u C S R → Nat → Nat → Nat → Nat → Prop
  | .stop, _, _, _, _ => True
  | .draw _ _ k, n,g,d,a => 0 < a ∧ ∀ x, Fits (k x) n g d (a-1)
  | .read _ k, n,g,d,a => 0 < g ∧ ∀ x, Fits (k x) n (g-1) d a
  | .issue _ k, n,g,d,a => 0 < n ∧ ∀ x, Fits (k x) (n-1) g d a
  | .dec _ _ k, n,g,d,a => 0 < d ∧ ∀ x, Fits (k x) n g (d-1) a

structure Instance (D : Type → Type) (u : Nat) (M C S R : Type) where
  row : Fin u → M → S → Key
  parse : Fin u → S → Key → Option M
  enc : Fin u → M → R → C
  coins : Key → R
  dummy : M
  messages : D M
  salts : D S

/-- Lexicographic comparison and the number of inspected positions.
The terminal length check counts as one inspection. -/
def earlier : Key → Key → Bool × Nat
  | [], [] => (false,1)
  | [], _::_ => (true,1)
  | _::_, [] => (false,1)
  | x::xs, y::ys =>
    if x = y then
      let z := earlier xs ys
      (z.1,z.2+1)
    else (decide (x < y),1)

theorem earlier_spec (x y : Key) :
    ((earlier x y).1 = true ↔ x < y) ∧ (earlier x y).2 ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [earlier, List.nil_lt_cons]
  | cons a xs ih =>
    cases y with
    | nil => simp [earlier, List.not_lt_nil]
    | cons b ys =>
      by_cases h : a = b
      · subst b
        simp [earlier,(ih ys).1,(ih ys).2]
      · simp [earlier,List.cons_lt_cons_iff,h]

/-- A scan uses one optional address as its accumulator. -/
def keep (best : Option Key) (x : Key) : Option Key :=
  match best with
  | none => some x
  | some y => some (if (earlier x y).1 then x else y)

theorem keep_some (x y : Key) : keep (some y) x = some (min y x) := by
  simp only [keep,(earlier_spec x y).1]
  split
  next h => rw [min_eq_right (le_of_lt h)]
  next h => rw [min_eq_left (le_of_not_gt h)]

def updateBest (row : M → Key) (best : Option Key) (hit : Option M) : Option Key :=
  match hit with
  | none => best
  | some m => keep best (row m)

def selectRows (check : X → Option M) (row : M → Key) (xs : List X) : Option Key :=
  xs.foldl (fun best x => updateBest row best (check x)) none

private theorem keep_min (xs : List Key) : xs.foldl keep none = xs.min? := by
  have aux (ys : List Key) (x : Key) :
      ys.foldl keep (some x) = some (ys.foldl min x) := by
    induction ys generalizing x with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons,keep_some,List.foldl_cons,ih]
  cases xs with
  | nil => rfl
  | cons x xs => exact aux xs x

theorem selectRows_min (check : X → Option M) (row : M → Key) (xs : List X) :
    selectRows check row xs = ((xs.filterMap check).map row).min? := by
  rw [←keep_min,List.foldl_map,List.foldl_filterMap]
  unfold selectRows
  congr 1
  funext best x
  cases h : check x <;> rfl

namespace Instance
variable (v : Instance D u M C S R)

def Lawful : Prop := ∀ i s x m, v.parse i s x = some m ↔ x = v.row i m s

variable [DecidableEq C]

def checkOne (i : Fin u) (ct : C × S) (x : Key) : Option M := do
  let m ← v.parse i ct.2 x
  if ct.1 = v.enc i m (v.coins x) then some m else none

def candidates (seen : List Key) (i : Fin u) (ct : C × S) :=
  seen.filterMap (v.checkOne i ct)

theorem candidates_length (seen : List Key) (i : Fin u) (ct : C × S) :
    (v.candidates seen i ct).length ≤ seen.length := List.length_filterMap_le ..

theorem candidates_iff (ok : v.Lawful) (seen : List Key) (i : Fin u) (ct : C × S) (m : M) :
    m ∈ v.candidates seen i ct ↔
      v.row i m ct.2 ∈ seen ∧ ct.1 = v.enc i m (v.coins (v.row i m ct.2)) := by
  rw [candidates,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,test⟩
    cases hm : v.parse i ct.2 x with
    | none => simp [checkOne,hm] at test
    | some y =>
      have eq := (ok i ct.2 x y).mp hm
      by_cases hy : ct.1 = v.enc i y (v.coins x)
      · have e : y = m := by simpa [checkOne,hm,hy] using test
        subst y
        subst x
        exact ⟨hx,hy⟩
      · simp [checkOne,hm,hy] at test
  · rintro ⟨hr,he⟩
    exact ⟨_,hr,by simp [checkOne, (ok i ct.2 _ m).mpr rfl, he]⟩

def respond (seen : List Key) (i : Fin u) (ct : C × S) : Option Key :=
  selectRows (v.checkOne i ct) (fun m => v.row i m ct.2) seen

theorem respond_min (seen : List Key) (i : Fin u) (ct : C × S) :
    v.respond seen i ct = ((v.candidates seen i ct).map (fun m => v.row i m ct.2)).min? :=
  selectRows_min _ _ _

end Instance

variable [DecidableEq C]

/-- Both issue and read check for overlap. A hit stops without a CPA call. -/
noncomputable def meter (v : Instance D u M C S R) (p : Prices) (b : Limits) :
    Control D u C S R → List Key → List Key → Script D u M C
  | .stop, _, _ => .done false
  | .draw Y data k, h,s =>
      .pay p.draw (p.staticSpace b + p.logs h.length s.length) 0
        (.sample Y data fun x => meter v p b (k x) h s)
  | .read x k, h,s =>
      .pay (p.readTime h.length) (p.staticSpace b + p.logs h.length (s.length+1)) 0
        (if x ∈ h then .done true else meter v p b (k (v.coins x)) h (x::s))
  | .issue i k, h,s =>
      .pay (p.issueTime h.length s.length) (p.staticSpace b + p.logs (h.length+1) s.length) 0
        (.sample M v.messages fun m => .sample S v.salts fun t =>
          let x := v.row i m t
          if x ∈ s ∨ x ∈ h then .done true else
            .ask i v.dummy m fun c => meter v p b (k (c,t)) (x::h) s)
  | .dec i ct k, h,s =>
      .pay (p.decTime s.length) (p.staticSpace b + p.logs h.length s.length) s.length
        (meter v p b (k (v.respond s i ct)) h s)

private theorem logs_le (p : Prices) (b : Limits) {h s : Nat} (hh : h ≤ b.slots) (hs : s ≤ b.reads) :
    p.staticSpace b + p.logs h s ≤ p.space b := by
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add hh hs))
    (Nat.mul_le_mul_right _ hs)) _

private theorem consume {n : Nat} (positive : 0 < n) (price : Nat) :
    n * price = (n-1) * price + price := by
  rw [← Nat.succ_mul, show (n-1).succ = n by omega]

set_option maxHeartbeats 700000 in
theorem safe_meter (v : Instance D u M C S R) (p : Prices) (b : Limits)
    (x : Control D u C S R) (h s : List Key) (n g d a T L E : Nat)
    (fit : Fits x n g d a) (hn : h.length + n ≤ b.slots) (hg : s.length + g ≤ b.reads)
    (time : p.remaining b n g d a ≤ T) (calls : n ≤ L) (tries : d * b.reads ≤ E) :
    Safe (meter v p b x h s) T (p.space b) L E := by
  induction x generalizing h s n g d a T L E with
  | stop => trivial
  | draw Y data k ih =>
    obtain ⟨pos,tail⟩ := fit
    unfold Prices.remaining at time
    rw [consume pos p.draw] at time
    exact ⟨by omega,logs_le p b (by omega) (by omega),by omega,fun y =>
      ih y h s n g d (a-1) _ _ _ (tail y) hn hg (by unfold Prices.remaining; omega) calls (by omega)⟩
  | read key k ih =>
    obtain ⟨pos,tail⟩ := fit
    have cost : p.readTime h.length ≤ p.readTime b.slots := by
      unfold Prices.readTime
      have aux := Nat.mul_le_mul_right p.compareRow (show h.length ≤ b.slots by omega)
      omega
    unfold Prices.remaining at time
    rw [consume pos (p.readTime b.slots)] at time
    simp only [meter,Safe]
    refine ⟨by omega,logs_le p b (by omega) (by omega),by omega,?_⟩
    split
    · trivial
    exact ih _ h (key::s) n (g-1) d a _ _ _ (tail _) hn (by simp; omega)
      (by unfold Prices.remaining; omega) calls (by omega)
  | issue i k ih =>
    obtain ⟨pos,tail⟩ := fit
    have cost : p.issueTime h.length s.length ≤ p.issueTime b.slots b.reads := by
      unfold Prices.issueTime
      have aux := Nat.mul_le_mul_right p.compareRow
        (show h.length + s.length ≤ b.slots + b.reads by omega)
      omega
    unfold Prices.remaining at time
    rw [consume pos (p.issueTime b.slots b.reads)] at time
    simp only [meter,Safe]
    refine ⟨by omega,logs_le p b (by omega) (by omega),by omega,?_⟩
    intro m t
    split
    · trivial
    exact ⟨by omega,fun c => ih (c,t) (_::h) s (n-1) g d a _ _ _ (tail _)
      (by simp; omega) hg (by unfold Prices.remaining; omega) (by omega) (by omega)⟩
  | dec i ct k ih =>
    obtain ⟨pos,tail⟩ := fit
    have cost : p.decTime s.length ≤ p.decTime b.reads := by
      unfold Prices.decTime
      have aux := Nat.mul_le_mul_right p.perCandidate (show s.length ≤ b.reads by omega)
      omega
    unfold Prices.remaining at time
    rw [consume pos (p.decTime b.reads)] at time
    rw [consume pos b.reads] at tries
    simp only [meter,Safe]
    exact ⟨by omega,logs_le p b (by omega) (by omega),by omega,
      ih _ h s n g (d-1) a _ _ _ (tail _) hn hg (by unfold Prices.remaining; omega) calls (by omega)⟩

noncomputable def prepare (p : Prices) (b : Limits) (data : D X)
    (v : X → Instance D u M C S R) (control : X → Control D u C S R) : Script D u M C :=
  .pay (p.fixed b) (p.staticSpace b) 0 (.sample X data fun t => meter (v t) p b (control t) [] [])

theorem safe_prepare (p : Prices) (b : Limits) (data : D X)
    (v : X → Instance D u M C S R) (control : X → Control D u C S R)
    (fit : ∀ t, Fits (control t) b.slots b.reads b.decaps b.steps) :
    Safe (prepare p b data v control) (p.time b) (p.space b) b.slots (b.decaps * b.reads) := by
  simp only [prepare,Safe,Prices.time]
  refine ⟨by omega,by unfold Prices.space; omega, by omega,fun t => ?_⟩
  exact safe_meter (v t) p b (control t) [] [] _ _ _ _ _ _ _ (fit t)
    (by simp) (by simp) (by omega) (by omega) (by omega)

end Frodo.Security.Figure5Matching.Resources
