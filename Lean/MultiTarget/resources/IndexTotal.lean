import IndexPoly

/-! Combine the measurements of the match index, oracle cache and
encryption service into the polynomial resource bounds. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed

/-- The setup term reserves Z bits per user. The cache event
bound already includes all users, so six strings per event suffice. -/
theorem total_time (src u a g m U B H D W Z E work calls cache bits : ℕ)
    (hw : work ≤ a*(64+10*U+12*B+20*H+3*D)+g*m*(5*B+H+8)+u*(5*D+16))
    (hc : calls ≤ g*m) (hr : cache ≤ (3*W+3)*(5*a+u+1)+1)
    (hb : bits ≤ (u+5*(5*a+u+1))*Z) :
    src+work+calls*E+cache+2*bits+(2*W+5)*(5*a+u+1) ≤ time src u a g m U B H D W Z E := by
  have h : bits ≤ 6*(5*a+u+1)*Z := hb.trans (Nat.mul_le_mul_right Z (by omega))
  have indexedWork := Nat.add_le_add (Nat.le_refl src) hw
  have service := Nat.add_le_add indexedWork (Nat.mul_le_mul_right E hc)
  have traffic := Nat.add_le_add (Nat.add_le_add service hr) (Nat.mul_le_mul_left 2 h)
  refine (Nat.add_le_add traffic (Nat.le_refl ((2*W+5)*(5*a+u+1)))).trans ?_
  unfold time
  exact le_of_eq (by ring)

/-- One encryption workspace suffices because the calls are sequential. -/
theorem total_space (src u a g m U B H D W Z F growth nodes addrBits fresh : ℕ)
    (hv : growth ≤ a*(U+B+H+3)+g*m*(B+1)+u*(D+4))
    (hn : nodes ≤ (W+1)*(5*a+u+1)) (hk : addrBits ≤ W*(5*a+u+1)) (hf : fresh ≤ 5*a+u+1) :
    src+growth+nodes+addrBits+fresh*(5*Z)+u*Z+F+4*(W+U+B+H+D+Z+1) ≤
      space src u a g m U B H D W Z F := by
  have index := Nat.add_le_add (Nat.add_le_add (Nat.le_refl src) hv) hn
  have payload := Nat.add_le_add (Nat.add_le_add index hk) (Nat.mul_le_mul_right (5*Z) hf)
  have resident := Nat.add_le_add (Nat.add_le_add payload (Nat.le_refl (u*Z))) (Nat.le_refl F)
  refine (Nat.add_le_add resident (Nat.le_refl (4*(W+U+B+H+D+Z+1)))).trans ?_
  unfold space
  exact le_of_eq (by ring)

end Frodo.Security.Figure5Matching.Resources.Indexed
