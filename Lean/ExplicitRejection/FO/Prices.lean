import FO.Polytime
import FO.Online

/-!
# Charging the interfaces

A pulse gets one interface block. For example this may include an address
computation and its inverse, one inherited gate, or an encryption predicate.
The internal word gates are billed separately, including predicate writes
in the match scan. The price cap must also cover controlled versions and
clean implementation of each primitive. A source need only supply its next
instruction. Source state generation and measurement costs are charged too.
-/
noncomputable section
namespace FO.Poly
variable {J V M C W : Type} {ℓ n q : ℕ} [Fintype W]

structure Prices (J : Type) where
  setup : ℕ
  finish : ℕ
  measurement : ℕ
  primitive : ℕ
  interface : J → ℕ

def Prices.bounded (p : Prices J) (c : ℕ) (s : Tree J V) : Prop :=
  p.setup ≤ c ∧ p.finish ≤ c ∧ p.measurement ≤ c ∧ p.primitive ≤ c ∧
  s.All (fun j => p.interface j ≤ c)

def billed (p : Prices J) (weight : J → ℕ) : Tree J V → ℕ
  | .stop => 0
  | .step j t => p.interface j + p.primitive * (weight j - 1) + billed p weight t
  | .branch _ l r => p.measurement + max (billed p weight l) (billed p weight r)

theorem billed_le (p : Prices J) {c : ℕ}
    (weight : J → ℕ) (hw : ∀ j, 1 ≤ weight j) (s : Tree J V) (hp : p.bounded c s) :
    billed p weight s ≤ c * duration weight s := by
  obtain ⟨_,_,hm,hu,hi⟩ := hp
  induction s with
  | stop => simp [billed,duration]
  | step j t ih =>
    rw [Tree.All] at hi
    have h : c * weight j = c + c * (weight j - 1) := by
      conv_lhs => rw [← Nat.add_sub_of_le (hw j), Nat.mul_add, Nat.mul_one]
    rw [billed, duration, Nat.mul_add, h]
    exact Nat.add_le_add (Nat.add_le_add hi.1 (Nat.mul_le_mul_right _ hu)) (ih hi.2)
  | branch _ l r hl hr =>
    rw [Tree.All] at hi
    rw [billed, duration, Nat.mul_add, Nat.mul_one, ← Nat.mul_max_mul_left]
    exact Nat.add_le_add hm (max_le_max (hl hi.1) (hr hi.2))

abbrev Tariff (M C W : Type) [Fintype W] (ℓ n : ℕ) :=
  Prices (Pulse M C (W × Bool) ℓ n)

def total (p : Tariff M C W ℓ n) (q : ℕ) (b : Device M C W ℓ n) : ℕ :=
  p.setup + p.finish + p.primitive * (Prepare.prepare n).length +
    billed p (gates q) b.program

theorem total_le (p : Tariff M C W ℓ n) {c : ℕ}
    (q : ℕ) (b : Device M C W ℓ n) (hp : p.bounded c b.program) :
    total p q b ≤ c * runtime q b := by
  have hg : ∀ j : Pulse M C (W × Bool) ℓ n, 1 ≤ gates q j := by
    intro j
    cases j <;> simp [gates]
    omega
  rw [total,runtime,Nat.mul_add,Nat.mul_add c 2, Nat.mul_two]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp.1 hp.2.1)
    (Nat.mul_le_mul_right _ hp.2.2.2.1)) (billed_le p _ hg _ hp)

/-- The same emitted program can be driven by one source response per step. -/
theorem online_build (a : Adaptive.Source M (Bits ℓ) C (Bits n) W)
    {T : ℕ} (ht : depth a.code ≤ T) :
    (unroll (online expose) T a.code).bindGates id = (build a).program :=
  online_tree a.code ht

theorem priced_bound (a : Adaptive.Source M (Bits ℓ) C (Bits n) W)
    (p : Tariff M C W ℓ n) {c qG qD T : ℕ} (hp : p.bounded c (build a).program)
    (hg : a.code.cost CGate.isG ≤ qG) (hd : a.code.cost CGate.isD ≤ qD)
    (ht : depth a.code ≤ T) :
    total p (qG+2) (build a) ≤ c * timeBound ℓ n qG qD T :=
  (total_le p _ _ hp).trans (Nat.mul_le_mul_left _ (execution_time _ hg hd ht))

/-- A polynomial majorant in the security parameter, including parameter zero. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ i, f i ≤ c * (i+1)^k

namespace PolyBound
variable {f g : ℕ → ℕ}
theorem const (c : ℕ) : PolyBound (fun _ => c) := ⟨c,0,by simp⟩

theorem mono (hg : PolyBound g) (hle : ∀ i, f i ≤ g i) : PolyBound f := by
  obtain ⟨c,k,h⟩ := hg
  exact ⟨c,k,fun i => (hle i).trans (h i)⟩

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun i => f i + g i) := by
  obtain ⟨a,j,ha⟩ := hf
  obtain ⟨b,k,hb⟩ := hg
  refine ⟨a+b,max j k,fun i => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ha i).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hb i).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun i => f i * g i) := by
  obtain ⟨a,j,ha⟩ := hf
  obtain ⟨b,k,hb⟩ := hg
  refine ⟨a*b,j+k,fun i => (Nat.mul_le_mul (ha i) (hb i)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem sq (hf : PolyBound f) : PolyBound (fun i => (f i)^2) := by
  simpa only [pow_two] using hf.mul hf
end PolyBound

open PolyBound in
theorem polynomial_overhead {l n g d t c : ℕ → ℕ}
    (hl : PolyBound l) (hn : PolyBound n) (hg : PolyBound g)
    (hd : PolyBound d) (ht : PolyBound t) (hc : PolyBound c) :
    PolyBound (fun i => c i * timeBound (l i) (n i) (g i) (d i) (t i)) := by
  have hq := hg.add (const 2)
  have hG := ((((const 1248).mul hq.sq).add ((const 352).mul hq)).add (const 50)).add
    ((const 8).mul hl)
  have hD := ((const 108).mul hq).add (const 48)
  exact hc.mul (((const 2).add hn).add ((((const 3).mul ht).add (hG.mul hg)).add (hD.mul hd)))

theorem polynomial_family {Msg Ct Work : ℕ → Type} [∀ i, Fintype (Work i)]
    {l n g d t c : ℕ → ℕ}
    (a : ∀ i, Adaptive.Source (Msg i) (Bits (l i)) (Ct i) (Bits (n i)) (Work i))
    (p : ∀ i, Tariff (Msg i) (Ct i) (Work i) (l i) (n i))
    (hp : ∀ i, (p i).bounded (c i) (build (a i)).program)
    (hg : ∀ i, (a i).code.cost CGate.isG ≤ g i)
    (hd : ∀ i, (a i).code.cost CGate.isD ≤ d i)
    (ht : ∀ i, depth (a i).code ≤ t i)
    (hl : PolyBound l) (hn : PolyBound n) (hG : PolyBound g)
    (hD : PolyBound d) (hT : PolyBound t) (hc : PolyBound c) :
    PolyBound (fun i => total (p i) (g i+2) (build (a i))) :=
  (polynomial_overhead hl hn hG hD hT hc).mono
    (fun i => priced_bound (a i) (p i) (hp i) (hg i) (hd i) (ht i))

end FO.Poly
