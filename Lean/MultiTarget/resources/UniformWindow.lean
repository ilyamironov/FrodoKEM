import UniformClock

/-! Computing the amplification exponent on unary counters. A comparison
charges one step to scan a pair of marks and one to retrace it. Copying
charges one read plus one step per mark written. Each new unary buffer is
read from the end just written. Old and new counters coexist during a copy.
The recursion records a trace cost for a loop, with fuel only to justify
termination. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Simulation

theorem window_le (t k : ℕ) (h : 2*t ≤ (2^k)^2) : logWindow t ≤ k := by
  unfold logWindow
  apply Nat.clog_le_of_le_pow
  by_contra bad
  have ge : 2^k ≤ Nat.sqrt (2*t-1) := by omega
  have b := (Nat.pow_le_pow_left ge 2).trans (Nat.sqrt_le' (2*t-1))
  have hp : 0 < (2 ^ k : ℕ)^2 := by positivity
  omega

private theorem exponent_bound (t : ℕ) : logWindow t ≤ 2*t := by
  unfold logWindow
  apply Nat.clog_le_of_le_pow
  have := Nat.lt_two_pow_self (n := 2*t)
  have := Nat.sqrt_le_self (2*t-1)
  omega

private def scan : ℕ → ℕ → Bool × ℕ
  | 0,_ => (true,1)
  | _+1,0 => (false,1)
  | a+1,b+1 => let z := scan a b; (z.1,z.2+2)

private theorem scan_spec (a b : ℕ) :
    ((scan a b).1 = true ↔ a ≤ b) ∧ (scan a b).2 ≤ 2*a+1 := by
  induction a generalizing b with
  | zero => simp [scan]
  | succ a ih =>
    cases b with
    | zero => simp [scan]
    | succ b =>
      have := (ih b).2
      simp [scan,(ih b).1]
      omega

private def copyMarks (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | x+1 => let z := copyMarks m x; (z.1+m,z.2+(m+1))

private theorem copy_spec (m x : ℕ) : copyMarks m x = (m*x,(m+1)*x+1) := by
  induction x with
  | zero => simp [copyMarks]
  | succ x ih => simp [copyMarks,ih,Nat.mul_succ]; omega

structure WindowCost where
  answer : ℕ
  time : ℕ
  space : ℕ

def windowSpace (t : ℕ) := 16*t+12
def windowTicks (t : ℕ) := (2*t+2)*windowSpace t

/-- The counter x starts at one. Each unsuccessful comparison increments
k and quadruples x. The impossible exhaustion branch returns a sentinel. -/
private def searchWindow (n : ℕ) : ℕ → ℕ → ℕ → WindowCost
  | 0,k,x => ⟨n+1,0,n+k+x+1⟩
  | r+1,k,x =>
    let c := scan n x
    if c.1 then ⟨k,c.2,n+k+x+1⟩
    else
      let q := copyMarks 4 x
      let y := searchWindow n r (k+1) q.1
      ⟨y.answer,c.2+q.2+1+y.time,max (n+k+x+q.1+2) y.space⟩

private theorem search_spec (t r k x : ℕ)
    (hx : x = (2^k)^2) (hk : k ≤ logWindow t) (hr : k+r = 2*t+1)
    (hb : x ≤ 8*t+1) :
    (searchWindow (2*t) r k x).answer = logWindow t ∧
    (searchWindow (2*t) r k x).time ≤ r*windowSpace t ∧
    (searchWindow (2*t) r k x).space ≤ windowSpace t := by
  have hu := exponent_bound t
  induction r generalizing k x with
  | zero => omega
  | succ r ih =>
    have hc := (scan_spec (2*t) x).2
    simp only [searchWindow, Nat.succ_mul r (windowSpace t)]
    split
    next h =>
      dsimp only
      have he : k = logWindow t := Nat.le_antisymm hk
        (window_le t k (hx ▸ (scan_spec (2*t) x).1.mp h))
      exact ⟨he, by unfold windowSpace; omega, by unfold windowSpace; omega⟩
    next h =>
      dsimp only
      have hl : x < 2*t := lt_of_not_ge fun he => h ((scan_spec (2*t) x).1.mpr he)
      have hn : k+1 ≤ logWindow t := by
        by_contra bad
        have he : k = logWindow t := by omega
        have hv := window_valid t
        rw [← he, ← hx] at hv
        omega
      have hq : 4*x = (2^(k+1))^2 := by rw [hx,pow_succ]; ring
      obtain ⟨ha,ht,hs⟩ := ih (k+1) (4*x) hq hn (by omega) (by omega)
      simp only [copy_spec, max_le_iff]
      unfold windowSpace at *
      exact ⟨ha,by omega,by omega,hs⟩

def counter (t : ℕ) : WindowCost :=
  let d := copyMarks 2 t
  let z := searchWindow d.1 (d.1+1) 0 1
  ⟨z.answer,d.2+1+z.time,max (t+d.1+2) z.space⟩

theorem counter_checked (t : ℕ) :
    (counter t).answer = logWindow t ∧ (counter t).time ≤ windowTicks t ∧
    (counter t).space ≤ windowSpace t := by
  obtain ⟨ha,ht,hs⟩ := search_spec t (2*t+1) 0 1 (by simp) (by omega) (by omega) (by omega)
  simp only [counter,copy_spec,max_le_iff,windowTicks]
  rw [Nat.succ_mul (2*t+1)]
  unfold windowSpace at *
  exact ⟨ha,by omega,by omega,hs⟩

theorem windowSpace_poly {t : ℕ → ℕ} (ht : Poly t) :
    Poly (fun n => windowSpace (t n)) :=
  ((Poly.const 16).mul ht).add (Poly.const 12)

theorem windowTicks_poly {t : ℕ → ℕ} (ht : Poly t) :
    Poly (fun n => windowTicks (t n)) :=
  (((Poly.const 2).mul ht).add (Poly.const 2)).mul (windowSpace_poly ht)

end Frodo.Security.SeedOnly.UniformGate
