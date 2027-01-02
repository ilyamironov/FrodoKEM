import ReaderObsArithmeticStack

/-! Multiplying live unary operands. The accumulator is at the front,
the loop counter is second, and the multiplicand stays below the
caller's registers. The loop consumes and removes both operands. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {α : Type}

namespace Box

def dropStep (d : ℕ) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop d).bind fun b =>
    if b.isSome then done (.inl ())
    else (pull d).bind fun _ => done (.inr ())

theorem dropStep_ok (a : Tape) (p : List Bits) (r : Bits) (k B : ℕ)
    (le : (bank p).length + p.length + r.length + k ≤ B) :
    (loop (dropStep p.length) () (α:=α)).OK a (frame p (marks k) r) ()
      a (home p r) [] ((k+1)*regCost B) := by
  induction k with
  | zero =>
    rw [zero_add,one_mul]
    apply stop
    unfold dropStep
    refine chain (pop_ok a p [] r) (first (pull_ok a p r false) (done_ok _ _ _)) ?_
    simp only [regCost,bound,cost,List.length_nil]
    omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm _ (regCost B)]
    refine again (dropStep p.length) (xs:=[]) (t:=()) ?_ (ih (by omega))
    unfold dropStep
    exact chain (pop_ok a p (true::marks k) r) (done_ok _ _ _)
      (by simp only [regCost,bound,List.length_cons,marks_len]; omega)

def productStep (d : ℕ) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 1).bind fun b =>
    if b.isSome then
      (duplicate (d+2)).bind fun _ =>
      (loop (slideStep 0) ()).bind fun _ => done (.inl ())
    else (pull 1).bind fun _ => (loop (dropStep (d+1)) ()).bind fun _ => done (.inr ())

def productCost (M : ℕ) := regCost M + duplicateCost M + (M+1)*regCost M

def accumulator (p : List Bits) (r : Bits) (z i k : ℕ) :=
  frame [marks z] (marks i) (bank p ++ (pack (marks k) ++ r))

theorem acc_eq (p : List Bits) (r : Bits) (z i k : ℕ) :
    home (marks z::marks i::p) (pack (marks k) ++ r) = accumulator p r z i k := by
  simp [accumulator,frame,home,show bank [] = [] from rfl]

theorem slide_acc (a : Tape) (p : List Bits) (r : Bits) (z i k M : ℕ)
    (le : 2*i+1 + (bank p).length + (2*k+1) + r.length+z+k ≤ M) :
    (loop (slideStep 0) () (α:=α)).OK a
      (frame [] (marks k) (bank (marks z::marks i::p) ++ (pack (marks k) ++ r))) ()
      a (accumulator p r (z+k) i k) [] ((k+1)*regCost M) := by
  let tail := pack (marks i) ++ (bank p ++ (pack (marks k) ++ r))
  have h := slideStep_ok (α:=α) a [] tail z k M
    (by simp only [tail,show bank [] = [] from rfl,List.length_nil,List.length_append,plen,marks_len];omega)
  simp only [duo,tail,accumulator,frame,home,bank_cons,show bank [] = [] from rfl,
    List.append_assoc,List.nil_append,List.append_nil] at h ⊢
  exact h

theorem productStep_ok (a : Tape) (p : List Bits) (r : Bits) (z i k B : ℕ)
    (le : (bank p).length + p.length + r.length + z + i + k + i*k ≤ B) :
    (loop (productStep p.length) () (α:=α)).OK a (accumulator p r z i k) ()
      a (frame [] (marks (z+i*k)) (bank p ++ r)) []
      ((i+1)*productCost (10*(B+1))) := by
  let M := 10*(B+1)
  induction i generalizing z with
  | zero =>
    rw [zero_mul,Nat.add_zero,zero_add,one_mul]
    apply stop
    have drop := dropStep_ok (α:=α) a (marks z::p) r k M
      (by simp only [bank_cons,List.length_append,plen,marks_len,List.length_cons,M];omega)
    rw [duo_eq,duo_tail] at drop
    let tail := bank p ++ (pack (marks k) ++ r)
    have cut := pull_ok (α:=α) a [marks z] tail false
    rw [duo_tail [] tail z] at cut
    simp only [show bank [] = [] from rfl,List.nil_append] at cut
    unfold productStep
    refine chain (pop_ok a [marks z] [] tail)
      (first cut (first drop (done_ok _ _ _))) ?_
    have u := Nat.mul_le_mul_right (regCost M) (show k+1 ≤ M+1 by unfold M;omega)
    change _ ≤ productCost M
    simp only [productCost,cost,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,
      List.length_cons,List.length_append,plen,marks_len,tail]
    unfold regCost at u ⊢
    unfold M at u ⊢
    omega
  | succ i ih =>
    rw [Nat.succ_mul] at le
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ (productCost _),
      show z+(i*k+k) = z+k+i*k by omega]
    refine again (productStep p.length) (xs:=[]) (t:=()) ?_ (ih (z+k) (by omega))
    have dup := duplicate_ok (α:=α) a (marks z::marks i::p) r k M
      (by simp only [bank_cons,List.length_append,plen,marks_len,List.length_cons,M];omega)
    rw [acc_eq] at dup
    have step := slide_acc (α:=α) a p r z i k M (by unfold M;omega)
    unfold productStep
    refine chain (pop_ok a [marks z] (true::marks i) (bank p ++ (pack (marks k) ++ r)))
      (first dup (first step (done_ok _ _ _))) ?_
    have u := Nat.mul_le_mul_right (regCost M) (show k+1 ≤ M+1 by unfold M;omega)
    change _ ≤ productCost M
    simp only [productCost,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,
      List.length_cons,List.length_append,plen,marks_len]
    unfold regCost at u ⊢
    unfold M at u ⊢
    omega

def product (d : ℕ) : Box α Unit :=
  (add 0 false).bind fun _ => loop (productStep d) ()

def multiplyCost (B : ℕ) := 100*(B+1)+(B+1)*productCost (10*(B+1))

theorem product_ok (a : Tape) (p : List Bits) (r : Bits) (i k B : ℕ)
    (le : (bank p).length + p.length + r.length + i + k + i*k ≤ B) :
    (product p.length (α:=α)).OK a (duo p r i k) ()
      a (frame [] (marks (i*k)) (bank p ++ r)) [] (multiplyCost B) := by
  have h := productStep_ok (α:=α) a p r 0 i k B (by omega)
  rw [zero_add] at h
  let tail := pack (marks i) ++ (bank p ++ (pack (marks k) ++ r))
  have a₀ := add_ok (α:=α) a [] tail false
  have eq : home [] (false::tail) = accumulator p r 0 i k := by
    simp only [accumulator,frame,home,bank_cons,show bank [] = [] from rfl,
      List.append_assoc,List.nil_append,tail]
    rfl
  rw [eq] at a₀
  unfold product
  refine chain a₀ h ?_
  have := Nat.mul_le_mul_right (productCost (10*(B+1))) (show i+1 ≤ B+1 by omega)
  simp only [multiplyCost,cost,List.length_nil,show bank [] = [] from rfl,tail,List.length_append,
    plen,marks_len]
  omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
