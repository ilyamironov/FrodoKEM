import MonitorPins

/-! Effect on bits of the disjoint register transfers. The map is
defined by the same recursion as the actual CNOTs. Its specification
is pointwise on the two intervals and on all spectator wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
open scoped Classical
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 440000
variable {w n x y : ℕ}

def cnot (i j : Fin (w+1)) (r : Bits (w+1)) : Bits (w+1) :=
  Function.update r j (r j ^^ r i)

def move (s : Bool) (i j : Fin (w+1)) (r : Bits (w+1)) : Bits (w+1) :=
  if s then cnot i j (cnot j i (cnot i j r)) else cnot i j r

theorem move_src (s : Bool) {i j : Fin (w+1)} (h : i ≠ j) (r : Bits (w+1)) :
    move s i j r i = if s then r j else r i := by
  cases s
  · simp [move,cnot,h]
  · simp only [move,ite_true,cnot,Function.update_of_ne h,Function.update_self]
    cases r i <;> cases r j <;> rfl

theorem move_dst (s : Bool) {i j : Fin (w+1)} (h : i ≠ j) (r : Bits (w+1)) :
    move s i j r j = if s then r i else r j ^^ r i := by
  cases s
  · simp [move,cnot]
  · simp only [move,ite_true,cnot,Function.update_of_ne h,Function.update_of_ne h.symm,
      Function.update_self]
    cases r i <;> cases r j <;> rfl

theorem move_frame (s : Bool) {i j k : Fin (w+1)} (hi : k ≠ i) (hj : k ≠ j)
    (r : Bits (w+1)) : move s i j r k = r k := by
  cases s <;> simp [move,cnot,hi,hj]

/-- The argument of the incoming amplitude. Each lane is its own
inverse and distinct lanes act on disjoint pairs. -/
def transfer (s : Bool) (x y : ℕ) : ℕ → Bits (w+1) → Bits (w+1)
  | 0, r => r
  | n+1, r => move s (wire w x) (wire w y) (transfer s (x+1) (y+1) n r)

private theorem distinct {a b : ℕ} (ha : a < w) (hb : b < w) (h : a ≠ b) :
    wire w a ≠ wire w b := by
  intro e
  exact h ((wire_val ha).symm.trans ((congrArg Fin.val e).trans (wire_val hb)))

variable (s : Bool) (hx : x+n ≤ w) (hy : y+n ≤ w)
    (disjoint : x+n ≤ y ∨ y+n ≤ x)
    (r : Bits (w+1))

include hx hy in
theorem transfer_frame (k : Fin (w+1)) (i : k.val < x ∨ x+n ≤ k.val)
    (j : k.val < y ∨ y+n ≤ k.val) : transfer s x y n r k = r k := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have a : k ≠ wire w x := by
      intro he
      have e := (congrArg Fin.val he).trans (wire_val (show x < w by omega))
      omega
    have b : k ≠ wire w y := by
      intro he
      have e := (congrArg Fin.val he).trans (wire_val (show y < w by omega))
      omega
    rw [transfer,move_frame s a b]
    exact ih (by omega) (by omega) (by omega) (by omega)

include hx hy disjoint in
theorem transfer_pair (j : ℕ) (hj : j < n) :
    transfer s x y n r (wire w (x+j)) =
      (if s then r (wire w (y+j)) else r (wire w (x+j))) ∧
    transfer s x y n r (wire w (y+j)) =
      (if s then r (wire w (x+j)) else r (wire w (y+j)) ^^ r (wire w (x+j))) := by
  induction n generalizing x y j with
  | zero => omega
  | succ n ih =>
    have dx : x < w := by omega
    have dy : y < w := by omega
    have h := distinct dx dy (by omega)
    cases j with
    | zero =>
      have clean (k : Fin (w+1)) (a : k.val = x ∨ k.val = y) :
          transfer s (x+1) (y+1) n r k = r k :=
        transfer_frame s (by omega) (by omega) r k (by omega) (by omega)
      rw [Nat.add_zero x,Nat.add_zero y,transfer,move_src s h,move_dst s h,
        clean _ (Or.inl (wire_val dx)),clean _ (Or.inr (wire_val dy))]
      exact ⟨rfl,rfl⟩
    | succ j =>
      have off (a : ℕ) (ha : a = x ∨ a = y) :
          move s (wire w x) (wire w y) (transfer s (x+1) (y+1) n r) (wire w (a+(j+1))) =
            transfer s (x+1) (y+1) n r (wire w (a+(j+1))) :=
        move_frame s (distinct (by omega) dx (by omega)) (distinct (by omega) dy (by omega)) _
      rw [transfer,off x (Or.inl rfl),off y (Or.inr rfl),
        show x+(j+1) = x+1+j by omega,show y+(j+1) = y+1+j by omega]
      exact ih (by omega) (by omega) (by omega) j (by omega)

include hx hy disjoint in
theorem transfer_src (j : ℕ) (hj : j < n) :
    transfer s x y n r (wire w (x+j)) =
      if s then r (wire w (y+j)) else r (wire w (x+j)) :=
  (transfer_pair s hx hy disjoint r j hj).1

include hx hy disjoint in
theorem transfer_dst (j : ℕ) (hj : j < n) :
    transfer s x y n r (wire w (y+j)) =
      if s then r (wire w (x+j)) else r (wire w (y+j)) ^^ r (wire w (x+j)) :=
  (transfer_pair s hx hy disjoint r j hj).2

private theorem within {k : Fin (w+1)} (hi : x+n ≤ w) (h : x ≤ k.val ∧ k.val < x+n) :
    ∃ j < n, k = wire w (x+j) := by
  refine ⟨k.val-x,by omega,Fin.ext ?_⟩
  rw [wire_val (show x + (k.val-x) < w by omega)]
  omega

include hx hy disjoint in
theorem transfer_twice : transfer s x y n (transfer s x y n r) = r := by
  funext k
  by_cases i : x ≤ k.val ∧ k.val < x+n
  · obtain ⟨j,hj,rfl⟩ := within hx i
    rw [transfer_src s hx hy disjoint _ j hj,transfer_dst s hx hy disjoint _ j hj,
      transfer_src s hx hy disjoint _ j hj]
    cases s <;> rfl
  by_cases j : y ≤ k.val ∧ k.val < y+n
  · obtain ⟨l,hi,rfl⟩ := within hy j
    rw [transfer_dst s hx hy disjoint _ l hi,transfer_src s hx hy disjoint _ l hi,
      transfer_dst s hx hy disjoint _ l hi]
    cases s <;> simp
  have a : k.val < x ∨ x+n ≤ k.val := by omega
  have b : k.val < y ∨ y+n ≤ k.val := by omega
  rw [transfer_frame s hx hy _ k a b,transfer_frame s hx hy _ k a b]

def permutation : Equiv.Perm (Bits (w+1)) :=
  ⟨transfer s x y n,transfer s x y n,
   transfer_twice s hx hy disjoint,transfer_twice s hx hy disjoint⟩

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
