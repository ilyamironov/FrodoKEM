import MatHeaderSwap

/-! Repartition a frame into the compact oracle header and the spill.
Scratch indices can be any injection into the suffix. All remaining
suffix bits are spectators. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

abbrev Scratch (a k : ℕ) := Fin (a+3) ↪ Fin k

def slot (n : ℕ) (j : Scratch a k) (i : Fin (a+3)) := Fin.natAdd (a+n) (j i)
def address (n k : ℕ) (i : Fin a) := Fin.castAdd k (Fin.castAdd n i)
def work (a k : ℕ) (i : Fin n) := Fin.castAdd k (Fin.natAdd a i)

theorem slot_injective (n : ℕ) (j : Scratch a k) : Function.Injective (slot n j) := by
  intro i t h
  simpa [slot] using h

theorem slot_ne (j : Scratch a k) (t : Fin (a+3)) (i : Fin (a+n)) :
    slot n j t ≠ Fin.castAdd k i := by
  intro e
  have h := congrArg Fin.val e
  simp only [slot,Fin.val_natAdd,Fin.val_castAdd] at h
  omega

theorem work_ne (k : ℕ) (x : Fin n) (i : Fin a) :
    work a k x ≠ address n k i := by
  intro e
  have h := congrArg Fin.val e
  simp only [work,address,Fin.val_natAdd,Fin.val_castAdd] at h
  omega

def level (i : Fin a) := Fin.castAdd 3 i
def enable (a : ℕ) := Fin.natAdd a (0 : Fin 3)
def flag (a : ℕ) := Fin.natAdd a (1 : Fin 3)
def drive (a : ℕ) := Fin.natAdd a (2 : Fin 3)

theorem free_level (i : Fin a) (b : Fin 3) : Fin.natAdd a b ≠ level i := by
  intro e
  have h := congrArg Fin.val e
  simp only [level,Fin.val_natAdd,Fin.val_castAdd] at h
  omega

def slots (j : Scratch a k) (x : Fin n) : Pins a ((a+n)+k) where
  f := address n k
  g := slot n j ∘ level
  e := slot n j (enable a)
  t := slot n j (flag a)
  c := work a k x
  r := slot n j (drive a)
  apart := {
    et := fun h => by simpa [enable,flag] using slot_injective _ _ h
    ef := fun i => slot_ne _ _ _
    eg := fun i h => free_level i _ (slot_injective _ _ h)
    tf := fun i => slot_ne _ _ _
    tg := fun i h => free_level i _ (slot_injective _ _ h)
    fg := fun i l => (slot_ne _ _ _).symm
    gi := (slot_injective n j).comp (by intro i l h; simpa [level] using h) }
  inj := by intro i l h; simpa [address] using h
  ctrl := work_ne _ _
  drive := fun i => slot_ne _ _ _
  cr := (slot_ne _ _ _).symm
  ct := (slot_ne _ _ _).symm
  tr := fun h => by simpa [flag,drive] using slot_injective _ _ h

def merge (x : Word a) (y : Word n) : Word (a+n) := Fin.addCases x y

@[simp] theorem lo (x : Word a) (y : Word n) (i : Fin a) :
    merge x y (Fin.castAdd n i) = x i := by simp [merge]

@[simp] theorem hi (x : Word a) (y : Word n) (i : Fin n) :
    merge x y (Fin.natAdd a i) = y i := by simp [merge]

def packed (s : Word a) (x : Word n) (r : Word k) := merge (merge s x) r

@[simp] theorem slot_val (s : Word a) (x : Word n) (r : Word k) (j : Scratch a k)
    (i : Fin (a+3)) : packed s x r (slot n j i) = r (j i) := by simp [slot,packed]

@[simp] theorem address_val (s : Word a) (x : Word n) (r : Word k) :
    packed s x r ∘ address n k = s := by funext i; simp [packed,address]

@[simp] theorem work_val (s : Word a) (x : Word n) (r : Word k) (i : Fin n) :
    packed s x r (work a k i) = x i := by simp [packed,work]

theorem packed_rest (s t : Word a) (x : Word n) (r : Word k) (j : Fin ((a+n)+k))
    (off : outside (address n k (a:=a)) j) : packed t x r j = packed s x r j := by
  refine Fin.addCases (motive := fun j => outside (address n k (a:=a)) j →
    packed t x r j = packed s x r j) ?_ ?_ j off
  · intro l
    refine Fin.addCases ?_ ?_ l
    · intro i h; exact False.elim (h i rfl)
    · intro i _; simp [packed]
  · intro i _; simp [packed]

theorem packed_put (s : Word a) (x : Word n) (r : Word k) (i : Fin n) (b : Bool) :
    put (packed s x r) (work a k i) b = packed s (put x i b) r := by
  funext l
  refine Fin.addCases ?_ ?_ l
  · intro m
    refine Fin.addCases ?_ ?_ m
    · intro t
      change put _ _ _ (address n k t) = packed _ _ _ (address n k t)
      rw [other _ _ (work_ne k i t).symm]
      simp [packed,address]
    · intro t
      by_cases h : t = i
      · subst t
        change put _ _ _ (work a k i) = packed _ _ _ (work a k i)
        rw [put_here,work_val,work_val,put_here]
      have hn : work a k t ≠ work a k i := by simpa [work]
      change put _ _ _ (work a k t) = packed _ _ _ (work a k t)
      rw [other _ _ hn,work_val,work_val,other _ _ h]
  · intro t
    have hn : Fin.natAdd (a+n) t ≠ work a k i := by
      intro e; have h := congrArg Fin.val e
      simp only [work,Fin.val_natAdd,Fin.val_castAdd] at h
      omega
    rw [other _ _ hn]
    simp [packed]


def pack (r : Word k) (v : H × Word a) (x : Word n) : Reg H ((a+n)+k) :=
  (v.1,packed v.2 x r)

def clean (j : Scratch a k) (r : Word k) := ∀ i, r (j i) = false

def get (j : Scratch a k) (v : H × Word a) (i : Fin n) : List (Atom H ((a+n)+k)) :=
  matchFrame (address n k) (slot n j ∘ level) (slot n j (enable a)) (work a k i) v

def move (j : Scratch a k) (v t : H × Word a) (i : Fin n) : List (Atom H ((a+n)+k)) :=
  (slots j i).exchange v t

theorem get_bound (j : Scratch a k) (v : H × Word a) (i : Fin n) :
    (get j v i).length ≤ 4*a+3 := match_size ..

theorem move_bound (j : Scratch a k) (v t : H × Word a) (i : Fin n) :
    (move j v t i).length ≤ 17*a+15 := (slots j i).size v t

variable [DecidableEq H]

theorem get_run (j : Scratch a k) (r : Word k) (free : clean j r)
    (u v : H × Word a) (x : Word n) (i : Fin n) :
    Runs (get j v i) (pack r u x) (pack r u (put x i (decide (u=v)))) := by
  have d : Apart (address n k) (slot n j ∘ level) (slot n j (enable a)) (work a k i) :=
    { (slots j i).apart with
      et := slot_ne _ _ _
      tf := work_ne _ _
      tg := fun _ => (slot_ne _ _ _).symm }
  have out := match_run u.1 (packed u.2 x r) _ _ _ _ v d
    (by simp [free _]) (fun s => by simp [free _])
  rw [address_val,Prod.mk.eta,packed_put] at out
  exact out

theorem move_run (j : Scratch a k) (r : Word k) (free : clean j r)
    (u v t : H × Word a) (x : Word n) (i : Fin n) :
    Runs (move j v t i) (pack r u x) (pack r (trans u v t (x i)) x) := by
  apply (slots j i).exchange_run
  · exact ⟨(slot_val _ _ _ _ _).trans (free _),fun l => (slot_val _ _ _ _ _).trans (free _)⟩
  · exact (slot_val _ _ _ _ _).trans (free _)
  · exact (slot_val _ _ _ _ _).trans (free _)
  · simp only [slots,address_val,work_val,Prod.mk.eta]
  · exact packed_rest u.2 _ x r
end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
