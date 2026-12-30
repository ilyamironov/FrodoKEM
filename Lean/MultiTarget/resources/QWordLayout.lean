import QWord
import Mathlib.Data.List.OfFn

/-! Explicit binary layouts for all scratch wires. The arrays contain
only partial products, sums and carries. No read-only input or output
bit is included in the auxiliary space count. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.Word
variable {d : ℕ}

def chainLayout : (n : ℕ) → Chain n → List Bool
  | 0,_ => []
  | n+1,s => s.2.1 :: s.2.2 :: chainLayout n s.1

theorem chainLayout_length (n : ℕ) (s : Chain n) : (chainLayout n s).length = chainBits n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chainLayout,List.length_cons,ih,chainBits]

theorem chainLayout_inj (n : ℕ) : Function.Injective (chainLayout n) := by
  induction n with
  | zero => exact fun _ _ _ => @Subsingleton.elim Unit _ _ _
  | succ n ih =>
    intro a b h
    simp only [chainLayout,List.cons.injEq] at h
    exact Prod.ext (ih h.2.2) (Prod.ext h.1 h.2.1)

def bits (x : BitVec d) := List.ofFn fun i : Fin d => x.getLsbD i.val

theorem bits_inj : Function.Injective (bits (d:=d)) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simpa [bits,hi] using this

def stackLayout (d : ℕ) : (n : ℕ) → Stack d n → List Bool
  | 0,_ => []
  | n+1,s => (stackLayout d n s.1 ++ bits s.2.1) ++ chainLayout d s.2.2

theorem stackLayout_length (d n : ℕ) (s : Stack d n) :
    (stackLayout d n s).length = stackBits d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stackLayout,List.length_append,ih,chainLayout_length,bits,List.length_ofFn,stackBits]

theorem stackLayout_inj (d n : ℕ) : Function.Injective (stackLayout d n) := by
  induction n with
  | zero => exact fun _ _ _ => @Subsingleton.elim Unit _ _ _
  | succ n ih =>
    intro a b h
    rw [stackLayout,stackLayout] at h
    obtain ⟨h₁,h₂⟩ := List.append_inj' h (by simp only [chainLayout_length])
    obtain ⟨h₃,h₄⟩ := List.append_inj h₁ (by simp only [stackLayout_length])
    exact Prod.ext (ih h₃) (Prod.ext (bits_inj h₄) (chainLayout_inj d h₂))

theorem chain_clear (n : ℕ) : chainLayout n (clear n) = List.replicate (chainBits n) false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chainLayout,clear,ih,chainBits,List.replicate_succ]

theorem stack_clear (d n : ℕ) :
    stackLayout d n (zeroStack d n) = List.replicate (stackBits d n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz : bits (0 : BitVec d) = List.replicate d false := by simp [bits,List.ofFn_const]
    simp only [stackLayout,zeroStack,chain_clear,ih,stackBits,hz,List.replicate_append_replicate]

/-- The whole gate sequence is an involution even when scratch starts
dirty. Only the interpretation as a sum needs all-zero scratch. -/
theorem ripple_dirty (x y z : BitVec d) (s : Chain d) :
    ripple x y z s = (z ^^^ result d (forward x y d s).1,s,addGates d) := by
  simp only [ripple,copy_eq,restore,forward_cost,addGates_eq]
  rw [show 6*d+d+6*d = 13*d by omega]

theorem ripple_twice (x y z : BitVec d) (s : Chain d) :
    let r := ripple x y z s
    ripple x y r.1 r.2.1 = (z,s,addGates d) := by
  simp only [ripple_dirty,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem product_dirty (x y z : BitVec d) (s : Stack d d) :
    product x y z s = (z ^^^ total d d (rows x y d s).1,s,mulGates d) := by
  simp only [product,copy_eq,erase_rows,rows_cost,mulGates_eq]
  rw [show 7*(d*d)+d+7*(d*d) = 14*(d*d)+d by omega]

theorem product_twice (x y z : BitVec d) (s : Stack d d) :
    let r := product x y z s
    product x y r.1 r.2.1 = (z,s,mulGates d) := by
  simp only [product_dirty,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

end Frodo.Security.SeedOnly.UniformGate.Arithmetic.Word
