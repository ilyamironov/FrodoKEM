import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A family is polynomially bounded when one pair of constants works for
all input sizes, including zero. Bounds are on natural counts, without
rounding through logarithms or floating point. -/
namespace Frodo.Security.Simulation

def Poly (f : ℕ → ℕ) : Prop := ∃ a k : ℕ, ∀ n, f n ≤ a * (n+1)^k

namespace Poly
variable {f g : ℕ → ℕ}

theorem of_le (h : Poly g) (le : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨a,k,h⟩ := h
  exact ⟨a,k,fun n => (le n).trans (h n)⟩

theorem const (c : ℕ) : Poly (fun _ => c) :=
  ⟨c,0,fun _ => by simp⟩

theorem size : Poly (fun n => n) :=
  ⟨1,1,fun n => by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨a,k,h⟩ := hf
  obtain ⟨b,l,t⟩ := hg
  refine ⟨a+b,k+l,fun n => (Nat.add_le_add (h n) (t n)).trans ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨a,k,h⟩ := hf
  obtain ⟨b,l,t⟩ := hg
  refine ⟨a*b,k+l,fun n => (Nat.mul_le_mul (h n) (t n)).trans ?_⟩
  rw [pow_add, mul_mul_mul_comm]

theorem pow (k : ℕ) (h : Poly f) : Poly (fun n => (f n)^k) := by
  obtain ⟨a,l,t⟩ := h
  refine ⟨a^k,l*k,fun n => (Nat.pow_le_pow_left (t n) k).trans ?_⟩
  rw [mul_pow, pow_mul]

theorem sub (h : Poly f) : Poly (fun n => f n - g n) :=
  h.of_le (fun _ => Nat.sub_le ..)

theorem comp (hf : Poly f) (hg : Poly g) : Poly (fun n => f (g n)) := by
  obtain ⟨a,k,h⟩ := hf
  exact ((const a).mul ((hg.add (const 1)).pow k)).of_le fun n => h (g n)

/-- The smallest positive amplification window with L² ≥ 2t is
polynomial whenever the query budget t is. -/
theorem window {t L : ℕ → ℕ} (ht : Poly t)
    (minimal : ∀ n, L n ≤ 1 ∨ (L n - 1)^2 < 2*t n) : Poly L := by
  apply (((const 2).mul ht).add (const 1)).of_le
  intro n
  rcases minimal n with h | h
  · omega
  have sq : L n - 1 ≤ (L n - 1)^2 := by
    generalize L n - 1 = k
    cases k <;> simp [pow_two, Nat.succ_mul]
  omega

end Poly
end Frodo.Security.Simulation
