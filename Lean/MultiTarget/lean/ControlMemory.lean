import ControlLines

/-! History registers start in known blank states. At each measurement the
    outcome is written reversibly into the next fresh register. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 430000
set_option maxRecDepth 5000

variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k : ℕ}

def visible (I Y : Type) : (n : ℕ) → Space I Y n → I :=
  Nat.rec (motive := fun d => Space I Y d → I) id (fun _ f a => f a.2)

def wrap (z : Y) (ψ : State I) : State (Y × I) :=
  WithLp.toLp 2 fun a => if a.1 = z then ψ a.2 else 0

def blank (z : Y) (v : State I) : (n : ℕ) → State (Space I Y n) :=
  Nat.rec (motive := fun d => State (Space I Y d)) v (fun d w => wrap (I := Space I Y d) z w)

theorem blank_succ (z : Y) (v : State I) (n : ℕ) :
    blank z v (n+1) = wrap z (blank z v n) := rfl

theorem wrap_row (z : Y) (v : State I) (y : Y) :
    row (wrap z v) y = if y = z then v else 0 := by
  ext i
  by_cases e : y = z <;> simp [row,wrap,e]

theorem blank_zero (z : Y) (n : ℕ) : blank z (0 : State I) n = 0 := by
  induction n with
  | zero => rfl
  | succ d ih =>
    rw [blank_succ,ih]
    ext ⟨a,b⟩
    simp [wrap]; rfl

theorem blank_norm (z : Y) (v : State I) (n : ℕ) : ‖blank z v n‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ d ih =>
    rw [blank_succ,← ih]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖wrap z (blank z v d)‖ ^ 2 = ‖blank z v d‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Y × Space I Y d => ℂ),Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp only [wrap,WithLp.ofLp_toLp, ↓reduceIte]
      exact (PiLp.norm_sq_eq_of_L2 _ _).symm
    · intro y _ ne
      simp [wrap,ne]
    · simp

theorem blank_cut (z : Y) (f : I → Y) (v : State I) (n : ℕ) (x : Space I Y n) (y : Y) :
    blank z (cut f y v) n x =
      if f (visible I Y n x) = y then blank z v n x else 0 := by
  induction n with
  | zero => rfl
  | succ d ih =>
    obtain ⟨a,b⟩ := (x : Y × Space I Y d)
    change (if a = z then blank z (cut f y v) d b else 0) =
      if f (visible I Y d b) = y then (if a = z then blank z v d b else 0) else 0
    by_cases h : a = z <;> simp [h]
    exact ih b

def liftGate (Y : Type) [Fintype Y] (U : Unitary I) : (n : ℕ) → Unitary (Space I Y n) :=
  Nat.rec (motive := fun d => Unitary (Space I Y d)) U (fun d V => act (B := Space I Y d) (fun _ : Y => V))

def liftLine (Y : Type) [Fintype Y] (p : Line I J M H msg k) :
    (n : ℕ) → Line (Space I Y n) J M H msg k :=
  Nat.rec (motive := fun d => Line (Space I Y d) J M H msg k) p
    (fun d b => Line.merge (I := Space I Y d) (fun _ : Y => b))

def liftEvent (Y : Type) [Fintype Y] (e : Finset I) : (n : ℕ) → Finset (Space I Y n) :=
  Nat.rec (motive := fun d => Finset (Space I Y d)) e
    (fun d a => unionEvent (I := Space I Y d) (fun _ : Y => a))

theorem blank_gate (z : Y) (U : Unitary I) (v : State I) (n : ℕ) :
    liftGate Y U n (blank z v n) = blank z (U v) n := by
  induction n with
  | zero => rfl
  | succ d ih =>
    change act (fun _ : Y => liftGate Y U d) (wrap z (blank z v d)) = wrap z (blank z (U v) d)
    ext ⟨y,i⟩
    change liftGate Y U d (row (wrap z (blank z v d)) y) i =
      (if y = z then blank z (U v) d i else 0)
    rw [wrap_row]
    by_cases e : y = z <;> simp [e,ih]

theorem blank_line (z : Y) (p : Line I J M H msg k) (v : State I) (n : ℕ) (h : H) :
    (liftLine Y p n).step h (blank z v n) = blank z (p.step h v) n := by
  induction n with
  | zero => rfl
  | succ d ih =>
    change (Line.merge (fun _ : Y => liftLine Y p d)).step h (wrap z (blank z v d)) =
      wrap z (blank z (p.step h v) d)
    ext ⟨y,i⟩
    change (liftLine Y p d).step h (row (wrap z (blank z v d)) y) i =
      (if y = z then blank z (p.step h v) d i else 0)
    rw [wrap_row]
    by_cases e : y = z
    · simp [e,ih]
    · simp [e,Line.step]

theorem blank_mass (z : Y) (e : Finset I) (v : State I) (n : ℕ) :
    QROM.acceptMass (liftEvent Y e n) (blank z v n) = QROM.acceptMass e v := by
  induction n with
  | zero => rfl
  | succ d ih =>
    change QROM.acceptMass (unionEvent (fun _ : Y => liftEvent Y e d)) (wrap z (blank z v d)) = _
    rw [mass_rows,Finset.sum_eq_single z]
    · rw [wrap_row, ite_eq_left rfl]; exact ih
    · intro y _ ne
      simp [wrap_row, ne, QROM.acceptMass]
    · simp

def recordPerm (z : Y) (f : I → Y) (n : ℕ) : Equiv.Perm (Y × Space I Y n) where
  toFun a := (Equiv.swap z (f (visible I Y n a.2)) a.1,a.2)
  invFun a := (Equiv.swap z (f (visible I Y n a.2)) a.1,a.2)
  left_inv := by rintro ⟨y,i⟩; simp
  right_inv := by rintro ⟨y,i⟩; simp

def record (z : Y) (f : I → Y) (n : ℕ) : Unitary (Y × Space I Y n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (recordPerm z f n)

theorem record_row (z : Y) (f : I → Y) (n : ℕ) (v : State I) (y : Y) :
    row (record z f n (wrap z (blank z v n))) y = blank z (cut f y v) n := by
  ext i
  rw [blank_cut]
  change (if Equiv.swap z (f (visible I Y n i)) y = z then blank z v n i else 0) = _
  have a : Equiv.swap z (f (visible I Y n i)) y = z ↔ f (visible I Y n i) = y := by
    rw [← (Equiv.swap _ _).eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    exact eq_comm
  simp only [a]

end
end Frodo.Security.QuantumPuncture.Rewind.Control
