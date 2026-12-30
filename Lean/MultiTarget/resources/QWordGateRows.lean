import QWordGateCore

/-! Prefix invariants for the static ripple and the partial-product rows.
All addresses are offsets in the work register. The circuit does not read
any values while choosing the controls for a gate. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule
open Word
variable {d : ℕ}

def Clean (m : Mem) (t n : ℕ) := ∀ i, t ≤ i → i < t+n → m i = false

def sums (t : ℕ) : Bus := fun i => some (t+2*i)

def cin (t : ℕ) : Bus
  | 0 => none
  | n+1 => some (t+2*n+1)

def add (t : ℕ) (a b : Bus) : ℕ → List Slot
  | 0 => []
  | n+1 => add t a b n ++ pair (t+2*n) (a n) (b n) (cin t n)

theorem add_length (t : ℕ) (a b : Bus) (n : ℕ) : (add t a b n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add,pair,triple,ih,Nat.mul_succ]

theorem add_range (t : ℕ) (a b : Bus) (n : ℕ) : Range t (t+2*n) (add t a b n) := by
  induction n with
  | zero => simp [Range,add]
  | succ n ih =>
    rw [add,Nat.mul_succ,← Nat.add_assoc]
    exact ih.join (pair_range _ _ _ _) (by omega) (by omega)

theorem ripple_step (t : ℕ) (a b : Bus) (m : Mem) (x y : BitVec d)
    (hx : Holds m t a x) (hy : Holds m t b y) (clean : Clean m t (2*d))
    (n : ℕ) (hn : n ≤ d) :
    let r := exec (add t a b n) m
    (∀ i < n, r (t+2*i) = (x+y).getLsbD i) ∧
    pin r (t+2*n) (cin t n) = BitVec.carry n x y false := by
  induction n with
  | zero => simp [cin,pin]
  | succ n ih =>
    obtain ⟨past,cinEq⟩ := ih (by omega)
    have rng := add_range t a b n
    have pre := fun i hi => rng.same m i (Or.inl hi)
    obtain ⟨ha,xa⟩ := hx.lift (Nat.le_add_right t (2*n)) pre n hn
    obtain ⟨hb,yb⟩ := hy.lift (Nat.le_add_right t (2*n)) pre n hn
    have hc : ∀ i, cin t n = some i → i < t+2*n := by
      cases n <;> simp [cin]; omega
    have z (i : ℕ) (lo : t+2*n ≤ i) (hi : i < t+2*d) :
        exec (add t a b n) m i = false :=
      (rng.same m i (Or.inr lo)).trans (clean _ (by omega) hi)
    have step := pair_eq (exec (add t a b n) m) (t+2*n) (a n) (b n) (cin t n)
      ha hb hc (z _ le_rfl (by omega)) (z _ (by omega) (by omega))
    simp only [xa,yb,cinEq] at step
    simp only [add,exec_append]
    constructor
    · intro i hi
      by_cases h : i = n
      · subst i
        rw [BitVec.getLsbD_add hn]
        exact step.1
      · rw [(pair_range _ _ _ _).same _ _ (Or.inl (by omega))]
        exact past i (by omega)
    · rw [cin,pin,ite_eq_left (by omega),BitVec.carry_succ]
      exact step.2

theorem add_correct (t : ℕ) (a b : Bus) (m : Mem) (x y : BitVec d)
    (hx : Holds m t a x) (hy : Holds m t b y) (clean : Clean m t (2*d)) :
    Holds (exec (add t a b d) m) (t+2*d) (sums t) (x+y) := by
  intro i hi
  have h : t+2*i < t+2*d := by omega
  exact ⟨by simp [sums,h],by rw [sums,pin,ite_eq_left h]; exact (ripple_step t a b m x y hx hy clean d le_rfl).1 i hi⟩

def rowA (a : Bus) (k : ℕ) : Bus := fun i => if i < k then none else a (i-k)
def rowB (b : Bus) (k : ℕ) : Bus := fun _ => b k

theorem plane_correct (t : ℕ) (a b : Bus) (m : Mem) (x y : BitVec d)
    (hx : Holds m t a x) (hy : Holds m t b y) (clean : Clean m t d)
    (k : ℕ) (hk : k < d) :
    Holds (exec (plane t (rowB b k) (rowA a k) d) m) (t+d) (line t)
      (if y.getLsbD k then x <<< k else 0) := by
  intro i hi
  have h : t+i < t+d := by omega
  have hi' : i-k < d := by omega
  have hs : ∀ j, rowA a k i = some j → j < t := by
    unfold rowA
    split
    · simp
    · exact (hx _ hi').1
  refine ⟨by simp [line,h],?_⟩
  rw [line,pin,ite_eq_left h,plane_bit _ _ _ _ _ _ hi (hy _ hk).1 hs,clean _ (by omega) h]
  have he := layer_bit (row x y k) 0 hi
  rw [row_eq] at he
  rw [he]
  simp only [rowB,(hy k hk).2,rowA,row,fire]
  by_cases e : i < k
  · simp [e,pin]
  · simp [e,(hx _ hi').2]

def beginRow (t d k : ℕ) := t + 3*(k*d)

theorem beginRow_succ (t d k : ℕ) :
    beginRow t d (k+1) = beginRow t d k + d + 2*d := by
  unfold beginRow
  rw [Nat.succ_mul k d]
  omega

def prev (t d : ℕ) : ℕ → Bus
  | 0 => fun _ => none
  | k+1 => sums (beginRow t d k + d)

def mul (t d : ℕ) (a b : Bus) : ℕ → List Slot
  | 0 => []
  | k+1 =>
    let s := beginRow t d k
    mul t d a b k ++ plane s (rowB b k) (rowA a k) d ++ add (s+d) (prev t d k) (line s) d

theorem mul_length (t d : ℕ) (a b : Bus) (n : ℕ) : (mul t d a b n).length = 7*(n*d) := by
  induction n with
  | zero => simp [mul]
  | succ n ih =>
    simp only [mul,List.length_append,ih,plane_len,add_length,Nat.succ_mul n d]
    omega

theorem mul_range (t d : ℕ) (a b : Bus) (n : ℕ) :
    Range t (beginRow t d n) (mul t d a b n) := by
  induction n with
  | zero => simp [mul,Range]
  | succ n ih =>
    rw [mul,beginRow_succ]
    have h : t ≤ beginRow t d n := Nat.le_add_right ..
    exact (ih.join (plane_range _ _ _ _) h (by omega)).join (add_range _ _ _ _)
      (by omega) (by omega)

theorem mul_steps (t : ℕ) (a b : Bus) (m : Mem) (x y : BitVec d)
    (hx : Holds m t a x) (hy : Holds m t b y) (clean : Clean m t (3*(d*d)))
    (n : ℕ) (hn : n ≤ d) :
    Holds (exec (mul t d a b n) m) (beginRow t d n) (prev t d n)
      (total d n (rows x y n (zeroStack d n)).1) := by
  induction n with
  | zero => intro i hi; simp [total,prev,pin]
  | succ n ih =>
    have h := ih (by omega)
    let s := beginRow t d n
    let p := exec (mul t d a b n) m
    let q := exec (plane s (rowB b n) (rowA a n) d) p
    have lo : t ≤ s := Nat.le_add_right ..
    have hi : s+d+2*d ≤ t+3*(d*d) := by
      rw [show s+d+2*d = beginRow t d (n+1) from (beginRow_succ ..).symm]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right d hn)) t
    have pr := mul_range t d a b n
    have qr := plane_range s (rowB b n) (rowA a n) d
    have hpre : ∀ i < t, p i = m i := fun i e => pr.same m i (Or.inl e)
    have hpost (i) (e : s ≤ i) (f : i < s+d+2*d) : p i = false :=
      (pr.same m i (Or.inr e)).trans (clean i (by omega) (by omega))
    have hrow := plane_correct s a b p x y (hx.lift lo hpre) (hy.lift lo hpre)
      (fun i e f => hpost i e (by omega)) n hn
    have hsum := h.lift (t:=s+d) (Nat.le_add_right ..)
      (fun i e => qr.same p i (Or.inl e))
    have clearSum : Clean q (s+d) (2*d) := fun i e f =>
      (qr.same p i (Or.inr e)).trans (hpost i (by omega) f)
    simp only [mul,exec_append,beginRow_succ,prev,total_succ]
    exact add_correct (s+d) _ _ q _ _ hsum hrow clearSum

theorem mul_correct (t : ℕ) (a b : Bus) (m : Mem) (x y : BitVec d)
    (hx : Holds m t a x) (hy : Holds m t b y) (clean : Clean m t (3*(d*d))) :
    Holds (exec (mul t d a b d) m) (t+3*(d*d)) (prev t d d) (x*y) := by
  rw [← total_mul]
  exact mul_steps t a b m x y hx hy clean d le_rfl

end Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule
