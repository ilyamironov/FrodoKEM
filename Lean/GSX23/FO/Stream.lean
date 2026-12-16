import FO.Tape

/-!
# Suffix scans for the physical database

For a fixed address and new coin label we scan each physical slot once,
including padding. The accumulator holds the unmodified suffix, the suffix
after an update, and the original cell. Both suffixes are truncated to q
slots. Every output coordinate reads only a constant number of neighboring
coordinates. Correctness is for *all* tapes, including holes and duplicate keys.
-/
namespace FO.Poly

variable {M R C : Type} {q : ℕ}

structure Buffer (M R : Type) (q : ℕ) where
  raw : Tape M R q
  changed : Tape M R q
  found : Option R

def readStep [DecidableEq M] (x : M) (a : Option (M × R)) (s : Option R) : Option R :=
  match a with
  | none => s
  | some (y,r) => if x = y then some r else s

def matchStep [DecidableEq C] (E : M → R → C) (c : C) (a : Option (M × R))
    (s : Option M) : Option M :=
  match a with
  | none => s
  | some (y,r) => if E y r = c then some y else s

def init (q : ℕ) (x : M) (v : Option R) : Buffer M R q :=
  ⟨fun _ => none, fun i => if i.val = 0 then v.map (x,·) else none, none⟩

/-- Reads position i-k, clamping the unused negative offsets to zero. -/
def back (t : Tape M R q) (i : Fin q) (k : ℕ) : Option (M × R) :=
  t ⟨i.val-k, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

def rawAt (a : Option (M × R)) (i : Fin q) (cur prev : Option (M × R)) :
    Option (M × R) :=
  match a with
  | none => cur
  | some z => if i.val = 0 then some z else prev

def stepAt [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R)) (i : Fin q)
    (cur prev prev2 oldChanged oldPrevChanged : Option (M × R)) : Option (M × R) :=
  match a with
  | none => oldChanged
  | some (y,r) =>
    if x < y then
      match v with
      | none => if i.val = 0 then some (y,r) else prev
      | some t => if i.val = 0 then some (x,t) else if i.val = 1 then some (y,r) else prev2
    else if x = y then
      match v with
      | none => cur
      | some t => if i.val = 0 then some (x,t) else prev
    else if i.val = 0 then some (y,r) else oldPrevChanged

def step [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R)) (u : Buffer M R q) :
    Buffer M R q where
  raw := fun i => rawAt a i (u.raw i) (back u.raw i 1)
  changed := fun i => stepAt x v a i (u.raw i) (back u.raw i 1) (back u.raw i 2)
    (u.changed i) (back u.changed i 1)
  found := readStep x a u.found

lemma fold_find [DecidableEq M] (x : M) (t : Tape M R q) :
    (List.ofFn t).foldr (readStep x) none = findKey x (unpack t) := by
  unfold unpack
  induction List.ofFn t with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | none => simpa [readStep] using ih
    | some z => simp [findKey, readStep, ih]

lemma fold_match [DecidableEq C] (E : M → R → C) (c : C) (t : Tape M R q) :
    (List.ofFn t).foldr (matchStep E c) none = firstMatch E c (unpack t) := by
  unfold unpack
  induction List.ofFn t with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | none => simpa [matchStep] using ih
    | some z => simp [firstMatch, matchStep, ih]

section
variable [LinearOrder M]

private def suffix (q : ℕ) (x : M) (v : Option R) (l : List (M × R)) : Buffer M R q :=
  ⟨pack q l, pack q (alter x v l), findKey x l⟩

private lemma init_eq (x : M) (v : Option R) : init q x v = suffix q x v [] := by
  simp only [init, suffix, alter, findKey, Buffer.mk.injEq]
  refine ⟨?_, ?_, trivial⟩
  · funext i; simp [pack]
  · funext i
    cases v <;> cases hi : i.val <;> simp [putHead, pack, hi]

private lemma step_suffix (x : M) (v : Option R) (z : M × R) (l : List (M × R)) :
    step x v (some z) (suffix q x v l) = suffix q x v (z :: l) := by
  obtain ⟨y,r⟩ := z
  simp only [step, suffix, Buffer.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext i
    cases hi : i.val <;> simp [pack,rawAt,back,hi]
  · funext i
    by_cases h : x < y
    · cases v <;> rcases hi : i.val with _ | _ | j <;>
        simp [pack, stepAt, back, alter, putHead, h, hi]
    · by_cases e : x = y
      · cases v <;> cases hi : i.val <;> simp [pack, stepAt, back, alter, putHead, e, hi]
      · cases hi : i.val <;> simp [pack, stepAt, back, alter, h, e, hi]

private lemma fold_suffix (x : M) (v : Option R) (l : List (Option (M × R))) :
    l.foldr (step x v) (init q x v) = suffix q x v (l.filterMap id) := by
  induction l with
  | nil => exact init_eq _ _
  | cons a t ih =>
    rw [List.foldr_cons, ih]
    cases a with
    | none => rfl
    | some z => exact step_suffix _ _ _ _

theorem fold_swap (x : M) (b : Box M R q) :
    let u := (List.ofFn b.1).foldr (step x b.2) (init q x b.2)
    (u.changed,u.found) = swapFn x b := by
  rw [fold_suffix]
  rfl

end
end FO.Poly
