import QWordLayout

/-! A static schedule for the word circuits. Each slot is a Toffoli on
two earlier wires. Repeating a control means CNOT. A missing control means
a static zero and lets the lowering omit the slot. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule
open Word
abbrev Mem := ℕ → Bool
abbrev Pin := Option ℕ
abbrev Bus := ℕ → Pin

def pin (m : Mem) (t : ℕ) : Pin → Bool
  | none => false
  | some a => if a < t then m a else false

structure Slot where
  t : ℕ
  a : Pin
  b : Pin

def Slot.act (g : Slot) (m : Mem) : Mem :=
  Function.update m g.t (fire (m g.t) (.ccx (pin m g.t g.a) (pin m g.t g.b)))

def exec (l : List Slot) (m : Mem) := l.foldl (fun s g => g.act s) m

@[simp] theorem exec_nil (m : Mem) : exec [] m = m := rfl
@[simp] theorem exec_cons (g : Slot) (l : List Slot) (m : Mem) :
    exec (g::l) m = exec l (g.act m) := rfl
@[simp] theorem exec_append (a b : List Slot) (m : Mem) :
    exec (a++b) m = exec b (exec a m) := List.foldl_append

theorem pin_congr {m n : Mem} {s t : ℕ} {a : Pin}
    (h : ∀ i < s, m i = n i) (ht : s ≤ t) (ha : ∀ i, a = some i → i < s) :
    pin m t a = pin n s a := by
  cases a with
  | none => rfl
  | some i =>
    have hi := ha i rfl
    simp [pin,hi,hi.trans_le ht,h i hi]

theorem act_other (g : Slot) (m : Mem) (i : ℕ) (h : i ≠ g.t) : g.act m i = m i :=
  Function.update_of_ne h _ _

@[simp] theorem act_self (g : Slot) (m : Mem) :
    g.act m g.t = (m g.t ^^ (pin m g.t g.a && pin m g.t g.b)) := by
  simp [Slot.act,fire]

theorem act_pin (g : Slot) (m : Mem) (a : Pin) :
    pin (g.act m) g.t a = pin m g.t a := by
  cases a with
  | none => rfl
  | some i =>
    by_cases hi : i < g.t
    · simp only [pin,hi,ite_true,act_other _ _ _ hi.ne]
    · simp [pin,hi]

theorem act_self_inv (g : Slot) (m : Mem) : g.act (g.act m) = m := by
  funext i
  by_cases hi : i = g.t
  · subst i; simp [act_pin]
  · rw [act_other _ _ _ hi,act_other _ _ _ hi]

theorem exec_inverse (l : List Slot) (m : Mem) : exec l.reverse (exec l m) = m := by
  induction l generalizing m with
  | nil => rfl
  | cons g l ih => simp only [List.reverse_cons,exec_cons,exec_append,ih,exec_nil,act_self_inv]

def Range (a b : ℕ) (l : List Slot) : Prop := ∀ g ∈ l, a ≤ g.t ∧ g.t < b

theorem Range.join {a b c : ℕ} {l r : List Slot}
    (h : Range a b l) (k : Range b c r) (hab : a ≤ b) (hbc : b ≤ c) : Range a c (l++r) := by
  intro g hg
  rcases List.mem_append.mp hg with e|e
  · have := h g e; omega
  · have := k g e; omega

theorem Range.same {a b : ℕ} {l : List Slot} (h : Range a b l)
    (m : Mem) (i : ℕ) (hi : i < a ∨ b ≤ i) : exec l m i = m i := by
  induction l generalizing m with
  | nil => rfl
  | cons g l ih =>
    rw [exec_cons,ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    exact act_other g m i (by have := h g (List.mem_cons_self ..); omega)

theorem Range.rev {a b : ℕ} {l : List Slot} (h : Range a b l) : Range a b l.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

theorem Range.congr {a b : ℕ} {l : List Slot} (h : Range a b l)
    (m n : Mem) (agree : ∀ i < b, m i = n i) :
    ∀ i < b, exec l m i = exec l n i := by
  induction l generalizing m n with
  | nil => exact agree
  | cons g l ih =>
    have ht := (h g (List.mem_cons_self ..)).2
    rw [exec_cons,exec_cons]
    apply ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    intro i hi
    by_cases e : i = g.t
    · subst i
      have hp (a : Pin) : pin m g.t a = pin n g.t a := by
        cases a with
        | none => rfl
        | some j =>
          by_cases hj : j < g.t
          · simp [pin,hj,agree j (hj.trans ht)]
          · simp [pin,hj]
      rw [act_self,act_self,hp,hp,agree g.t ht]
    · rw [act_other _ _ _ e,act_other _ _ _ e,agree _ hi]

variable {d : ℕ}

def Holds (m : Mem) (t : ℕ) (a : Bus) (x : BitVec d) :=
  ∀ i < d, (∀ j, a i = some j → j < t) ∧ pin m t (a i) = x.getLsbD i

theorem Holds.lift {m n : Mem} {s t : ℕ} {a : Bus} {x : BitVec d}
    (h : Holds m s a x) (ht : s ≤ t) (same : ∀ i < s, n i = m i) :
    Holds n t a x := by
  intro i hi
  obtain ⟨u,v⟩ := h i hi
  exact ⟨fun j hj => (u j hj).trans_le ht,(pin_congr same ht u).trans v⟩

def line (s : ℕ) : Bus := fun i => some (s+i)

/-- One independent Toffoli per position. Used for the partial-product
word and for the copy into the output (coincident controls). -/
def plane (t : ℕ) (a b : Bus) : ℕ → List Slot
  | 0 => []
  | n+1 => plane t a b n ++ [⟨t+n,a n,b n⟩]

theorem plane_len (t : ℕ) (a b : Bus) (n : ℕ) : (plane t a b n).length = n := by
  induction n <;> simp_all [plane]

theorem plane_range (t : ℕ) (a b : Bus) (n : ℕ) : Range t (t+n) (plane t a b n) := by
  induction n with
  | zero => simp [Range,plane]
  | succ n ih =>
    rw [plane]
    exact ih.join (by intro g h; simp at h; subst g; simp) (by omega) (by omega)

theorem plane_bit (m : Mem) (t : ℕ) (a b : Bus) (n i : ℕ) (hi : i < n)
    (ha : ∀ j, a i = some j → j < t) (hb : ∀ j, b i = some j → j < t) :
    exec (plane t a b n) m (t+i) = (m (t+i) ^^ (pin m t (a i) && pin m t (b i))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [plane,exec_append,exec_cons,exec_nil]
    have rng := plane_range t a b n
    by_cases h : i = n
    · subst i
      have stable := fun j hj => rng.same m j (Or.inl hj)
      have endbit := rng.same m (t+n) (Or.inr le_rfl)
      have aa := pin_congr stable (Nat.le_add_right t n) ha
      have bb := pin_congr stable (Nat.le_add_right t n) hb
      simp only [Slot.act,Function.update_self,fire,aa,bb,endbit]
    · rw [act_other _ _ _ (by dsimp only; omega)]
      exact ih (by omega)

/-- Three single-target slots in succession. -/
def triple (t : ℕ) (a b c x y z : Pin) : List Slot := [⟨t,a,x⟩,⟨t,b,y⟩,⟨t,c,z⟩]

theorem triple_range (t : ℕ) (a b c x y z : Pin) :
    Range t (t+1) (triple t a b c x y z) := by
  intro g hg
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl <;> simp

theorem triple_eq (m : Mem) (t : ℕ) (a b c x y z : Pin) :
    exec (triple t a b c x y z) m t =
      (m t ^^ (pin m t a && pin m t x) ^^ (pin m t b && pin m t y) ^^ (pin m t c && pin m t z)) := by
  have slot (u v : Pin) (n : Mem) :
      Slot.act ⟨t,u,v⟩ n t = (n t ^^ (pin n t u && pin n t v)) := act_self _ _
  have fixed (u v r : Pin) (n : Mem) : pin (Slot.act ⟨t,u,v⟩ n) t r = pin n t r :=
    act_pin _ _ _
  simp only [triple,exec_cons,exec_nil,slot,fixed]

def pair (t : ℕ) (a b c : Pin) :=
  triple t a b c a b c ++ triple (t+1) a a b b c c

theorem pair_range (t : ℕ) (a b c : Pin) : Range t (t+2) (pair t a b c) :=
  (triple_range t a b c a b c).join (triple_range (t+1) a a b b c c) (by omega) (by omega)

theorem pair_eq (m : Mem) (t : ℕ) (a b c : Pin)
    (ha : ∀ j, a = some j → j < t) (hb : ∀ j, b = some j → j < t)
    (hc : ∀ j, c = some j → j < t) (hz : m t = false) (hw : m (t+1) = false) :
    let n := exec (pair t a b c) m
    n t = (pin m t a ^^ (pin m t b ^^ pin m t c)) ∧
    n (t+1) = Bool.atLeastTwo (pin m t a) (pin m t b) (pin m t c) := by
  simp only [pair,exec_append]
  have r := triple_range t a b c a b c
  have stable := fun i hi => r.same m i (Or.inl hi)
  constructor
  · rw [(triple_range (t+1) a a b b c c).same _ _ (Or.inl (by omega)),triple_eq,hz]
    simp
  · rw [triple_eq,pin_congr stable (Nat.le_succ t) ha,pin_congr stable (Nat.le_succ t) hb,
      pin_congr stable (Nat.le_succ t) hc,r.same _ _ (Or.inr le_rfl),hw]
    exact congrArg Prod.fst (majority_eq (pin m t a) (pin m t b) (pin m t c))

end Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule
