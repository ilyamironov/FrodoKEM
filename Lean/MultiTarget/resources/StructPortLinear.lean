import MatFetchPort

/-! Response recoding for a controlled XOR query. In dimension at least two
the feedback shift F and G = I + F are both invertible over the binary field.
Their sum is the identity. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort
open Frodo GHS25.Selector QROM
open scoped Classical
noncomputable section
variable {n : ℕ}

def shift (wide : 2 ≤ n) (x : Bits n) : Bits n := fun i =>
  if h : i.val = 0 then x ⟨n-1, by omega⟩
  else x ⟨i.val-1, by omega⟩ ^^ (if i.val = 1 then x ⟨n-1, by omega⟩ else false)

def mix (wide : 2 ≤ n) (x : Bits n) : Bits n := wordXor x (shift wide x)

private theorem linear (wide : 2 ≤ n) (x y : Bits n) :
    shift wide (wordXor x y) = wordXor (shift wide x) (shift wide y) := by
  funext i
  simp only [shift,wordXor]
  split_ifs <;> simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem add_mix (wide : 2 ≤ n) (x y : Bits n) :
    mix wide (wordXor x y) = wordXor (mix wide x) (mix wide y) := by
  rw [mix,linear]
  funext i
  simp [mix,wordXor,Bool.xor_left_comm]

private theorem shift_zero (wide : 2 ≤ n) (x : Bits n)
    (h : ∀ i, shift wide x i = false) (i : Fin n) : x i = false := by
  have last : x ⟨n-1,by omega⟩ = false := h ⟨0,by omega⟩
  by_cases e : i.val = n - 1
  · exact (congrArg x (Fin.ext e)).trans last
  have r := h ⟨i.val+1,by omega⟩
  simp [shift,last] at r
  exact r

private theorem mix_zero (wide : 2 ≤ n) (x : Bits n)
    (h : ∀ i, mix wide x i = false) (i : Fin n) : x i = false := by
  have fst : x ⟨0,by omega⟩ = x ⟨n-1,by omega⟩ := by
    simpa [mix,wordXor,shift] using h ⟨0,by omega⟩
  have rest (k : ℕ) (hk : k+1 < n) : x ⟨k+1,hk⟩ = false := by
    induction k with
    | zero => simpa [mix,wordXor,shift,fst] using h ⟨1,hk⟩
    | succ k ih =>
      have prev := ih (by omega)
      simpa [mix,wordXor,shift,prev] using h ⟨k+1+1,hk⟩
  have nz (j : Fin n) (hj : 0 < j.val) : x j = false := by
    obtain ⟨_|k,hk⟩ := j
    · exact (Nat.lt_irrefl _ hj).elim
    exact rest k hk
  by_cases z : i.val = 0
  · rw [show i = ⟨0,by omega⟩ from Fin.ext z,fst]
    exact nz _ (by simp;omega)
  exact nz _ (by omega)

def response (wide : 2 ≤ n) (side : Bool) : Equiv.Perm (Bits n) :=
  let f := if side then mix wide else shift wide
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro x y he
    have hz : ∀ i, f (wordXor x y) i = false := by
      intro i
      have hh : f (wordXor x y) = wordXor (f x) (f y) := by
        unfold f
        split
        · exact add_mix wide x y
        · exact linear wide x y
      simp [hh,he,wordXor]
    funext i
    have hi : wordXor x y i = false := by
      unfold f at hz
      split at hz
      · exact mix_zero wide _ hz i
      · exact shift_zero wide _ hz i
    simpa [wordXor] using hi))

theorem response_xor (wide : 2 ≤ n) (side : Bool) (x y : Bits n) :
    response wide side (wordXor x y) =
      wordXor (response wide side x) (response wide side y) := by
  cases side
  · exact linear wide x y
  · exact add_mix wide x y

theorem response_sum (wide : 2 ≤ n) (x y : Bits n) :
    wordXor (wordXor y (response wide false x)) (response wide true x) = wordXor y x := by
  change wordXor (wordXor y (shift wide x)) (mix wide x) = _
  funext i
  simp [mix,wordXor,Bool.xor_left_comm,Bool.xor_comm]

end
end Frodo.Security.SeedOnly.UniformGate.StructPort
