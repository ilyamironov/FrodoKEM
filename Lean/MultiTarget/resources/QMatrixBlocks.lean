import QMatrixBank

/-! # Dot products and the two ciphertext blocks

Each entry uses a single accumulator. The first block adds one error
entry to the dot product. The second adds an error and an encoded message
entry. The same three word registers serve every output bit.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
variable {d n r c : ℕ}

namespace Words
variable (w : Words d)

def incCost := 2*w.plus + 3*d
def macCost := 2*w.times + w.incCost

def dot (x y : Fin n → Residue d) :=
  Fin.foldl n (fun p i => p.seq (w.mac (x i) (y i))) (Circuit.skip (Registers d))

theorem dot_apply (x y : Fin n → Residue d) :
    (w.dot x y).perm (blankRegs d) =
      (Fin.foldl n (fun a i => a + x i*y i) 0,0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold dot at *
    simp only [Fin.foldl_succ_last,Circuit.seq_apply]
    rw [ih (fun i => x i.castSucc) (fun i => y i.castSucc),mac_apply]

theorem dot_cost (x y : Fin n → Residue d) :
    (w.dot x y).gates = n*w.macCost ∧ (w.dot x y).aux ≤ w.temp := by
  induction n with
  | zero => exact ⟨(Nat.zero_mul _).symm, Nat.zero_le _⟩
  | succ n ih =>
    let prev := w.dot (fun i : Fin n => x i.castSucc) (fun i => y i.castSucc)
    have h : prev.gates = n*w.macCost ∧ prev.aux ≤ w.temp := ih _ _
    rw [dot,Fin.foldl_succ_last]
    change prev.gates + (w.times+w.incCost+w.times) = (n+1)*w.macCost ∧
      max prev.aux (max (max w.temp w.temp) w.temp) ≤ w.temp
    rw [h.1,max_self,max_self]
    exact ⟨by unfold macCost; ring, max_le h.2 le_rfl⟩

def product (A : Mat d r n) (B : Mat d n c) :=
  matrix fun i j => w.dot (A i) (fun k => B k j)

theorem product_clean (A : Mat d r n) (B : Mat d n c) (out : Mat d r c) :
    (w.product A B).perm (blankRegs d,out) = (blankRegs d,xorMat out (A*B)) := by
  simp only [product, matrix_apply, dot_apply]
  rfl

theorem product_cost (A : Mat d r n) (B : Mat d n c) :
    (w.product A B).gates = r*(c*(2*(n*w.macCost)+d)) ∧ (w.product A B).aux ≤ w.temp :=
  matrix_cost _ _ _ fun _ _ => w.dot_cost _ _

def sum (A B : Mat d r c) :=
  matrix (r:=r) (c:=c) fun i j => (w.inc (A i j)).seq (w.inc (B i j))

theorem sum_clean (A B out : Mat d r c) :
    (w.sum A B).perm (blankRegs d,out) = (blankRegs d,xorMat out (A+B)) := by
  simp only [sum,matrix_apply,blankRegs,Circuit.seq_apply,inc_apply,Fin.zero_add]
  rfl

theorem sum_cost (A B : Mat d r c) :
    (w.sum A B).gates = r*(c*(2*(w.incCost+w.incCost)+d)) ∧ (w.sum A B).aux ≤ w.temp :=
  matrix_cost _ _ _ fun _ _ => ⟨rfl, max_le le_rfl le_rfl⟩

private def asPair (d n : ℕ) :
    (Registers d × Body d n) ≃ (Registers d × Mat d 8 n × Mat d 8 8) where
  toFun t := (t.1, t.2.B', t.2.C)
  invFun t := (t.1, ⟨t.2.1, t.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : Mat d n n) (B : Mat d n 8) (S E : Mat d 8 n) (F M : Mat d 8 8)

private def leftBlock :=
  matrix fun i j => (w.dot (S i) fun k => A k j).seq (w.inc (E i j))

private def rightBlock :=
  matrix fun i j =>
    ((w.dot (S i) fun k => B k j).seq (w.inc (F i j))).seq (w.inc (M i j))

def blocks : Circuit (Registers d × Body d n) :=
  Circuit.relabel (asPair d n) ((w.leftBlock A S E).together (w.rightBlock B S F M))

theorem blocks_clean (out : Body d n) :
    (w.blocks A B S E F M).perm (blankRegs d,out) =
      (blankRegs d,xorBody out ⟨S*A+E,S*B+F+M⟩) := by
  change (asPair d n).symm (((w.leftBlock A S E).together (w.rightBlock B S F M)).perm
    (blankRegs d,out.B',out.C)) = _
  simp only [Circuit.together_apply,leftBlock,rightBlock,matrix_apply,
    Circuit.seq_apply,dot_apply,inc_apply]
  rfl

def blockCost (n : ℕ) :=
  8*(n*(2*(n*w.macCost+w.incCost)+d)) +
    8*(8*(2*(n*w.macCost+w.incCost+w.incCost)+d))

theorem blocks_cost :
    (w.blocks A B S E F M).gates = w.blockCost n ∧
    (w.blocks A B S E F M).aux ≤ w.temp := by
  have h₁ : (w.leftBlock A S E).gates = 8*(n*(2*(n*w.macCost+w.incCost)+d)) ∧
      (w.leftBlock A S E).aux ≤ w.temp := by
    refine matrix_cost _ _ _ ?_
    intro i j
    have h := w.dot_cost (S i) (fun k => A k j)
    exact ⟨congrArg (· + w.incCost) h.1, max_le h.2 le_rfl⟩
  have h₂ : (w.rightBlock B S F M).gates = 8*(8*(2*(n*w.macCost+w.incCost+w.incCost)+d)) ∧
      (w.rightBlock B S F M).aux ≤ w.temp := by
    refine matrix_cost _ _ _ ?_
    intro i j
    have h := w.dot_cost (S i) (fun k => B k j)
    exact ⟨congrArg (fun x => x + w.incCost + w.incCost) h.1,
      max_le (max_le h.2 le_rfl) le_rfl⟩
  exact ⟨congrArg₂ (· + ·) h₁.1 h₂.1, max_le h₁.2 h₂.2⟩

end Words
end Frodo.Security.SeedOnly.UniformGate.Arithmetic
