import StreamLoops

/-! Nondestructive register lookup. A pair of temporary unary stacks
moves a distant counter to the top and restores the original. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def transferStep (d : ℕ) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop (d+2)).bind fun b =>
    if b.isSome then (push 0 true).bind fun _ => done (.inl ())
    else done (.inr ())

def restoreStep (d : ℕ) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 0).bind fun b =>
    if b.isSome then
      (push 1 true).bind fun _ => (push (d+2) true).bind fun _ => done (.inl ())
    else (pull 0).bind fun _ => done (.inr ())

def triple (p : List Bits) (r : Bits) (i j k : ℕ) :=
  frame [] (marks i) (pack (marks j) ++ (bank p ++ (pack (marks k) ++ r)))

theorem triple_eq (p : List Bits) (r : Bits) (i j k : ℕ) :
    frame (marks i::marks j::p) (marks k) r = triple p r i j k := by
  simp [triple,frame,home,show bank [] = [] from rfl]

def regCost (B : ℕ) := 2000*(B+1)

theorem transfer_ok (a : Tape) (p : List Bits) (r : Bits) (i k B : ℕ)
    (le : (bank p).length+p.length+r.length+i+k ≤ B) :
    (loop (transferStep p.length) () (α:=α)).OK a (triple p r i 0 k) ()
      a (triple p r (i+k) 0 0) [] ((k+1)*regCost B) := by
  induction k generalizing i with
  | zero =>
    rw [zero_add,one_mul]
    apply stop
    have h := pop_ok (α:=α) a (marks i::marks 0::p) (marks 0) r
    rw [show (marks 0).tail = marks 0 from rfl,triple_eq] at h
    unfold transferStep
    refine chain h (done_ok _ _ _) ?_
    simp only [regCost,bound,bank_cons,List.length_cons,List.length_append,plen,marks_len]
    omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm _ (regCost B),show i+(k+1) = i+1+k by omega]
    refine again (transferStep p.length) (xs:=[]) (t:=()) ?_ (ih (i+1) (by omega))
    have h := pop_ok (α:=α) a (marks i::marks 0::p) (marks (k+1)) r
    rw [show (marks (k+1)).tail = marks k from rfl,triple_eq,triple_eq] at h
    unfold transferStep
    refine chain h (first (push_ok a [] (marks i) (pack (marks 0) ++
      (bank p ++ (pack (marks k) ++ r))) true) (done_ok _ _ _)) ?_
    simp only [regCost,bound,bank_cons,List.length_cons,List.length_append,plen,marks_len,
      show bank [] = [] from rfl,List.length_nil]
    omega

theorem restore_ok (a : Tape) (p : List Bits) (r : Bits) (i k B : ℕ)
    (le : (bank p).length+p.length+r.length+i+k ≤ B) :
    (loop (restoreStep p.length) () (α:=α)).OK a (triple p r k i i) ()
      a (frame [] (marks (i+k)) (bank p ++ (pack (marks (i+k)) ++ r))) [] ((k+1)*regCost B) := by
  induction k generalizing i with
  | zero =>
    rw [zero_add,one_mul]
    apply stop
    unfold restoreStep
    let z := pack (marks i) ++ (bank p ++ (pack (marks i) ++ r))
    refine chain (pop_ok a [] [] z) (first (pull_ok a [] z false) (done_ok _ _ _)) ?_
    simp only [regCost,bound,cost,show bank [] = [] from rfl,List.length_nil,List.length_append,
      plen,marks_len,z]
    omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm _ (regCost B),show i+(k+1) = i+1+k by omega]
    refine again (restoreStep p.length) (xs:=[]) (t:=()) ?_ (ih (i+1) (by omega))
    have h := push_ok (α:=α) a (marks k::marks (i+1)::p) (marks i) r true
    rw [show true :: marks i = marks (i+1) from rfl,triple_eq,triple_eq] at h
    let z := bank p ++ (pack (marks i) ++ r)
    have j := push_ok (α:=α) a [marks k] (marks i) z true
    have e (u : Bits) : frame [marks k] u z = frame [] (marks k) (pack u ++ z) := frame_snoc [] _ _ _
    rw [e,e] at j
    unfold restoreStep
    refine chain (pop_ok a [] (true::marks k) (pack (marks i) ++ z))
      (first j (first h (done_ok _ _ _))) ?_
    simp only [regCost,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,List.length_cons,
      List.length_append,plen,marks_len,z]
    omega

def duplicate (d : ℕ) : Box α Unit :=
  (add 0 false).bind fun _ =>
  (add 0 false).bind fun _ =>
  (loop (transferStep d) ()).bind fun _ =>
  loop (restoreStep d) ()

def duplicateCost (B : ℕ) := 100*(B+1)+2*((B+1)*regCost B)

theorem duplicate_ok (a : Tape) (p : List Bits) (r : Bits) (k B : ℕ)
    (le : (bank p).length+p.length+r.length+k ≤ B) :
    (duplicate p.length (α:=α)).OK a (home p (pack (marks k) ++ r)) ()
      a (frame [] (marks k) (bank p ++ (pack (marks k) ++ r))) [] (duplicateCost B) := by
  have h := transfer_ok (α:=α) a p r 0 k B (by omega)
  have j := restore_ok (α:=α) a p r 0 k B (by omega)
  rw [zero_add] at h j
  let z := bank p ++ (pack (marks k) ++ r)
  unfold duplicate
  refine chain (add_ok a [] z false) (first (add_ok a [] (false::z) false) (first h j)) ?_
  have v := Nat.mul_le_mul_right (regCost B) (show k+1 ≤ B+1 by omega)
  simp only [duplicateCost,cost,show bank [] = [] from rfl,List.length_nil,List.length_cons,
    List.length_append,plen,marks_len,z]
  omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
