import QMatrixBlocks
import QWord

/-! # Reversible FrodoPKE matrix arithmetic

The six input matrices are read-only controls. Both ciphertext matrices
are XOR targets. This part starts after matrix generation, sampling and
message encoding. The costs count X, CNOT and Toffoli gates with static
wire routing. The scratch bound excludes controls and output wires.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
set_option maxHeartbeats 100000
set_option maxRecDepth 6500
variable {d n r c : ℕ}

def wordOps (d : ℕ) : Words d where
  add := addXor
  mul := mulXor
  add_eq := addXor_eq
  mul_eq := mulXor_eq
  plus := addGates d
  times := mulGates d
  temp := max (addScratch d) (mulScratch d)

/-- Both products share a common cost per dot product. Uncomputing
doubles the arithmetic count. Copying each entry needs d CNOTs. -/
def matrixGates (d n : ℕ) :=
  8*n*(56*n*(d*d)+62*n*d+59*d) + 64*(56*n*(d*d)+62*n*d+117*d)

def matrixScratch (d : ℕ) := 3*d + 3*(d*d)

variable (A : Mat d n n) (B : Mat d n 8) (S E : Mat d 8 n) (F M : Mat d 8 8)

def matrixCircuit := (wordOps d).blocks A B S E F M

theorem matrix_clean (out : Body d n) :
    (matrixCircuit A B S E F M).perm (blankRegs d,out) =
      (blankRegs d,xorBody out ⟨S*A+E,S*B+F+M⟩) :=
  (wordOps d).blocks_clean A B S E F M out

theorem matrix_cost :
    (matrixCircuit A B S E F M).gates = matrixGates d n := by
  rw [matrixCircuit, ((wordOps d).blocks_cost A B S E F M).1]
  simp only [Words.blockCost, Words.macCost, Words.incCost, wordOps,
    addGates_eq, mulGates_eq, matrixGates]
  ring

private theorem self_le_sq (d : ℕ) : d ≤ d*d := by
  cases d with
  | zero => exact le_rfl
  | succ n => rw [Nat.mul_succ]; omega

private theorem temp_bound (d : ℕ) : (wordOps d).temp ≤ 3*(d*d) := by
  change max (addScratch d) (mulScratch d) ≤ _
  rw [addScratch_eq, mulScratch_eq]
  have := self_le_sq d
  omega

theorem matrix_space :
    3*d + (matrixCircuit A B S E F M).aux ≤ matrixScratch d :=
  Nat.add_le_add (Nat.le_refl _) (((wordOps d).blocks_cost A B S E F M).2.trans (temp_bound d))

/-- An explicit quadratic upper bound for dimensions and word widths
covering all Frodo profiles. -/
theorem matrix_bound (d n : ℕ) (hn : 64 ≤ n) (hd : 8 ≤ d) :
    matrixGates d n ≤ 585*(n*n)*(d*d) ∧ matrixScratch d ≤ 6*(d*d) := by
  have extra : 117*d ≤ 2*n*d :=
    Nat.mul_le_mul_right d (by omega)
  have bits : 8*n*d ≤ n*(d*d) := by
    calc
      _ ≤ d*n*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
      _ = _ := by ring
  have row : 56*n*(d*d)+62*n*d+117*d ≤ 65*(n*(d*d)) := by
    rw [Nat.mul_assoc 56, Nat.mul_assoc 62]
    rw [Nat.mul_assoc 8] at bits
    rw [Nat.mul_assoc 2] at extra
    omega
  have row' : 56*n*(d*d)+62*n*d+59*d ≤ 65*(n*(d*d)) := by omega
  constructor
  · unfold matrixGates
    refine (Nat.add_le_add (Nat.mul_le_mul_left (8*n) row') (Nat.mul_le_mul hn row)).trans ?_
    exact le_of_eq (by ring)
  · unfold matrixScratch
    have := self_le_sq d
    omega

/-- Include the read-only control registers in the basis permutation.
The cost is independent of their values. -/
structure MatrixInputs (d n : ℕ) where
  a : Mat d n n
  b : Mat d n 8
  s : Mat d 8 n
  e : Mat d 8 n
  f : Mat d 8 8
  m : Mat d 8 8

def MatrixInputs.kernel (x : MatrixInputs d n) := matrixCircuit x.a x.b x.s x.e x.f x.m

def matrixPerm (d n : ℕ) :
    Equiv.Perm (MatrixInputs d n × Registers d × Body d n) where
  toFun y := (y.1,y.1.kernel.perm y.2)
  invFun y := (y.1,y.1.kernel.perm.symm y.2)
  left_inv y := by simp
  right_inv y := by simp

theorem matrixPerm_clean (x : MatrixInputs d n) (out : Body d n) :
    matrixPerm d n (x,blankRegs d,out) =
      (x,blankRegs d,xorBody out ⟨x.s*x.a+x.e, x.s*x.b+x.f+x.m⟩) :=
  congrArg (fun z => (x,z)) (matrix_clean x.a x.b x.s x.e x.f x.m out)

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
