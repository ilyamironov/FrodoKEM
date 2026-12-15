import Selector.Base

/-!
Coherent cache of the tagged encryption expansion in the reference monitor.

A logical basis state has workspace z and compressed database d. The embedding
retains a unique cache c, so it preserves the probability of every event on
the original registers. A G call is written with the two matrix factors of
the compressed-read formula. The proof is valid for complex amplitudes and
any such matrix, without using unitarity. Extraction uses the least occupied
matching cell, including when several addresses match.
-/

namespace GHS25.Selector.Cache
open scoped Classical
noncomputable section

abbrev DB (X Y : Type) := X → Option Y
abbrev Amp (X R Z K : Type) := Z → DB X R → K
abbrev Extended (X R V Z K : Type) := Z → DB X R → DB X V → K

variable {X R V Z K : Type}

def expansion (T : R → V) (d : DB X R) : DB X V := fun x => (d x).map T

def embed [Zero K] (T : R → V) (v : Amp X R Z K) : Extended X R V Z K :=
  fun z d c => if c = expansion T d then v z d else 0

section
variable [DecidableEq X]

/-- Swapping blank with the addressed output is a single addressed local
gate in the query model of Reprogram.Calls. A blank seed does nothing. -/
def toggle (T : R → V) (d : DB X R) (x : X) (c : DB X V) : DB X V :=
  Function.update c x (Equiv.swap none ((d x).map T) (c x))

@[simp] theorem toggle_twice (T : R → V) (d : DB X R) (x : X) (c : DB X V) :
    toggle T d x (toggle T d x c) = c := by
  simp [toggle, Equiv.swap_apply_self, Function.update_idem, Function.update_eq_self]

theorem toggle_local (T U : R → V) (d : DB X R) (x : X) (c : DB X V)
    (h : ∀ r, d x = some r → T r = U r) :
    toggle T d x c = toggle U d x c := by
  have : (d x).map T = (d x).map U := by
    cases e : d x with
    | none => rfl
    | some r => simp [h r e]
  rw [toggle, toggle, this]

/-- The address is preserved by the inverse response permutation. -/
structure Port (X R Z : Type) where
  addr : Z → X
  back : Option R → Equiv.Perm Z
  retained : ∀ i z, addr (back i z) = addr z

def lookup (T : R → V) (P : Port X R Z) (v : Extended X R V Z K) : Extended X R V Z K :=
  fun z d c => v z d (toggle T d (P.addr z) c)

@[simp] theorem lookup_twice (T : R → V) (P : Port X R Z) (v : Extended X R V Z K) :
    lookup T P (lookup T P v) = v := by
  funext z d c
  simp only [lookup, toggle_twice]

theorem lookup_local [Nonempty R] [Zero K] (T U : R → V) (P : Port X R Z)
    (v : Extended X R V Z K)
    (h : ∀ z d c, v z d c ≠ 0 →
      T ((d (P.addr z)).getD (Classical.arbitrary R)) =
      U ((d (P.addr z)).getD (Classical.arbitrary R))) :
    lookup T P v = lookup U P v := by
  funext z d c
  by_cases live : ∃ a, v z d a ≠ 0
  · obtain ⟨a, ha⟩ := live
    have loc (r : R) (e : d (P.addr z) = some r) : T r = U r := by
      simpa [e] using h z d a ha
    exact congrArg (v z d) (toggle_local T U d (P.addr z) c loc)
  · have dead (a : DB X V) : v z d a = 0 := by_contradiction fun e => live ⟨a,e⟩
    exact (dead _).trans (dead _).symm

def omitted (T : R → V) (d : DB X R) (x : X) : DB X V :=
  Function.update (expansion T d) x none

@[simp] theorem omitted_update (T : R → V) (d : DB X R) (x : X) (r : Option R) :
    omitted T (Function.update d x r) x = omitted T d x := by
  funext y
  by_cases e : y = x
  · subst y
    simp [omitted]
  · simp [omitted, expansion, Function.update_of_ne e]

@[simp] theorem toggle_expansion (T : R → V) (d : DB X R) (x : X) :
    toggle T d x (expansion T d) = omitted T d x := by
  simp [toggle, expansion, omitted]

theorem erase [Zero K] (T : R → V) (P : Port X R Z) (v : Amp X R Z K)
    (z : Z) (d : DB X R) (c : DB X V) :
    lookup T P (embed T v) z d c =
      if c = omitted T d (P.addr z) then v z d else 0 := by
  have equiv : toggle T d (P.addr z) c = expansion T d ↔ c = omitted T d (P.addr z) := by
    constructor
    · intro h
      simpa using congrArg (toggle T d (P.addr z)) h
    · intro h
      rw [h, ← toggle_expansion, toggle_twice]
  simp only [lookup, embed, equiv]

section Read
variable [Fintype R] [Semiring K]

/-- The local two-sum formula in MeasuredCompileQuery.compressedRead_sum. -/
def readG (P : Port X R Z) (M : Option R → Option R → K) (v : Amp X R Z K) :
    Amp X R Z K := fun z d =>
  ∑ i, M (d (P.addr z)) i * ∑ j, M i j *
    v (P.back i z) (Function.update d (P.addr z) j)

def liftedG (P : Port X R Z) (M : Option R → Option R → K) (v : Extended X R V Z K) :
    Extended X R V Z K :=
  fun z d c => readG P M (fun w b => v w b c) z d

theorem commute_erased (T : R → V) (P : Port X R Z)
    (M : Option R → Option R → K) (v : Amp X R Z K) :
    liftedG P M (lookup T P (embed T v)) = lookup T P (embed T (readG P M v)) := by
  funext z d c
  rw [erase]
  simp only [liftedG, readG, erase, P.retained, omitted_update]
  by_cases eq : c = omitted T d (P.addr z) <;> simp [eq]

/-- Exactly two local lookup gates restore the cache on every amplitude. -/
theorem intertwine (T : R → V) (P : Port X R Z)
    (M : Option R → Option R → K) (v : Amp X R Z K) :
    lookup T P (liftedG P M (lookup T P (embed T v))) =
      embed T (readG P M v) := by
  rw [commute_erased, lookup_twice]

/-- The first erase can be omitted from a blank database. -/
theorem first (T : R → V) (P : Port X R Z)
    (M : Option R → Option R → K) (v : Amp X R Z K)
    (vacant : ∀ z d, v z d ≠ 0 → d (P.addr z) = none) :
    lookup T P (liftedG P M (embed T v)) = embed T (readG P M v) := by
  have h : lookup T P (embed T v) = embed T v := by
    funext z d c
    rw [erase]
    by_cases u : v z d = 0
    · simp [embed, u]
    · have e : omitted T d (P.addr z) = expansion T d := by
        have vac : expansion T d (P.addr z) = none := by simp [expansion, vacant z d u]
        exact (congrArg (Function.update (expansion T d) (P.addr z)) vac.symm).trans
          (Function.update_eq_self _ _)
      simp only [e, embed]
  simpa only [h] using intertwine T P M v

end Read
end

section Extract

variable [LinearOrder X] [Fintype X]

def least (s : Finset X) : Option X :=
  if h : s.Nonempty then some (s.min' h) else none

def trueHit (T : R → V) (test : X → R → V → Bool) (d : DB X R) : Option X :=
  least (Finset.univ.filter fun x =>
    match d x with
    | some r => test x r (T r)
    | none => false)

def cacheHit (test : X → R → V → Bool) (d : DB X R) (c : DB X V) : Option X :=
  least (Finset.univ.filter fun x =>
    match d x, c x with
    | some r, some w => test x r w
    | _, _ => false)

theorem cacheHit_eq (T : R → V) (test : X → R → V → Bool) (d : DB X R) :
    cacheHit test d (expansion T d) = trueHit T test d := by
  unfold cacheHit trueHit
  apply congrArg least
  apply Finset.filter_congr
  intro x _
  unfold expansion
  cases d x <;> rfl

/-- The test can include the public key, ciphertext, salt and exclusion list.
A record permutation can either write a fresh token or undo that write. -/
theorem extraction [Zero K] (T : R → V) (test : X → R → V → Bool)
    (out : Option X → Equiv.Perm Z) (v : Amp X R Z K) :
    (fun z d c => embed T v ((out (cacheHit test d c)).symm z) d c) =
      embed T (fun z d => v ((out (trueHit T test d)).symm z) d) := by
  funext z d c
  by_cases h : c = expansion T d
  · subst c
    rw [cacheHit_eq]
    rfl
  · simp [embed, h]

end Extract

/-- Intermediate operators acting only on the workspace preserve the invariant.
No linearity is needed beyond preserving zero in every database sector. -/
theorem workspace [Zero K] (T : R → V) (v : Amp X R Z K)
    (op : DB X R → (Z → K) → Z → K)
    (zero : ∀ d, op d 0 = 0) :
    (fun z d c => op d (fun y => embed T v y d c) z) =
      embed T (fun z d => op d (fun y => v y d) z) := by
  funext z d c
  by_cases h : c = expansion T d
  · simp [h, embed]
  · have e : (fun y => embed T v y d c) = 0 := by funext y; simp [embed, h]
    rw [e, zero]
    simp [embed, h]

/-- The initial cache of the transformed monitor is fixed before sampling T. -/
theorem empty [Zero K] (T : R → V) (v : Amp X R Z K)
    (vac : ∀ z d, v z d ≠ 0 → d = (fun _ => none)) :
    embed T v = fun z d c => if c = (fun _ => none) then v z d else 0 := by
  funext z d c
  by_cases h : v z d = 0
  · simp [embed, h]
  · obtain rfl := vac z d h
    rfl

/-- In particular, take mass to be squared modulus. The final cache can stay
in the workspace, since the flag is read on the original registers. -/
theorem marginal [Zero K] [Fintype (DB X V)] (mass : K → ℝ) (zero : mass 0 = 0)
    (T : R → V) (v : Amp X R Z K) (z : Z) (d : DB X R) :
    ∑ c, mass (embed T v z d c) = mass (v z d) := by
  rw [Finset.sum_eq_single (expansion T d)]
  · simp [embed]
  · intro c _ ne
    simp [embed, ne, zero]
  · simp

end
end GHS25.Selector.Cache
