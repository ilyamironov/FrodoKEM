import StreamIndex

/-! Temporary registers under a live context. To compose two unary
programs with the same interface, first move the first result past all
the caller's registers. The second program can use the original
register indices and leaves this temporary register intact. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
variable {α : Type}

namespace Box

def duo (p : List Bits) (r : Bits) (i k : ℕ) :=
  frame [] (marks i) (bank p ++ (pack (marks k) ++ r))

theorem duo_eq (p : List Bits) (r : Bits) (i k : ℕ) :
    frame (marks i::p) (marks k) r = duo p r i k := by
  simp [duo,frame,home,show bank [] = [] from rfl]

theorem duo_tail (p : List Bits) (r : Bits) (i : ℕ) :
    home (marks i::p) r = frame [] (marks i) (bank p ++ r) := by
  simp [frame,home,show bank [] = [] from rfl]

def slideStep (d : ℕ) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 0).bind fun b =>
    if b.isSome then (push (d+1) true).bind fun _ => done (.inl ())
    else (pull 0).bind fun _ => done (.inr ())

theorem slideStep_ok (a : Tape) (p : List Bits) (r : Bits) (i k B : ℕ)
    (le : (bank p).length + p.length + r.length + i + k ≤ B) :
    (loop (slideStep p.length) () (α:=α)).OK a (duo p r k i) ()
      a (home p (pack (marks (i+k)) ++ r)) [] ((k+1)*regCost B) := by
  induction k generalizing i with
  | zero =>
    rw [zero_add,one_mul]
    apply stop
    unfold slideStep
    let z := bank p ++ (pack (marks i) ++ r)
    refine chain (pop_ok a [] [] z) (first (pull_ok a [] z false) (done_ok _ _ _)) ?_
    simp only [regCost,bound,cost,show bank [] = [] from rfl,List.length_nil,List.length_append,
      plen,marks_len,z]
    omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm _ (regCost B),show i+(k+1) = i+1+k by omega]
    refine again (slideStep p.length) (xs:=[]) (t:=()) ?_ (ih (i+1) (by omega))
    have h := push_ok (α:=α) a (marks k::p) (marks i) r true
    rw [show true :: marks i = marks (i+1) from rfl,duo_eq,duo_eq] at h
    unfold slideStep
    refine chain (pop_ok a [] (true::marks k) (bank p ++ (pack (marks i) ++ r)))
      (first h (done_ok _ _ _)) ?_
    simp only [regCost,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,
      List.length_cons,List.length_append,plen,marks_len]
    omega

def slide (d : ℕ) : Box α Unit :=
  (add (d+1) false).bind fun _ => loop (slideStep d) ()

def slideCost (B : ℕ) := 100*(B+1)+(B+1)*regCost B

theorem slide_ok (a : Tape) (p : List Bits) (r : Bits) (k B : ℕ)
    (le : (bank p).length + p.length + r.length + k ≤ B) :
    (slide p.length (α:=α)).OK a (frame [] (marks k) (bank p ++ r)) ()
      a (home p (pack (marks k) ++ r)) [] (slideCost B) := by
  have h := add_ok (α:=α) a (marks k::p) r false
  rw [duo_tail,duo_tail] at h
  have t := slideStep_ok (α:=α) a p r 0 k B (by omega)
  rw [zero_add] at t
  unfold slide
  refine chain h t ?_
  have := Nat.mul_le_mul_right (regCost B) (show k+1 ≤ B+1 by omega)
  simp only [slideCost,cost,bank_cons,List.length_cons,List.length_append,plen,marks_len]
  omega

def drainStep (minus : Bool) (d : ℕ) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop (d+1)).bind fun b =>
    if b.isSome then
      if minus then (pop 0).bind fun _ => done (.inl ())
      else (push 0 true).bind fun _ => done (.inl ())
    else (pull (d+1)).bind fun _ => done (.inr ())

def combine (minus : Bool) (i k : ℕ) := if minus then i-k else i+k

theorem drain_ok (minus : Bool) (a : Tape) (p : List Bits) (r : Bits) (i k B : ℕ)
    (le : (bank p).length + p.length + r.length + i + k ≤ B) :
    (loop (drainStep minus p.length) () (α:=α)).OK a (duo p r i k) ()
      a (frame [] (marks (combine minus i k)) (bank p ++ r)) [] ((k+1)*regCost B) := by
  induction k generalizing i with
  | zero =>
    rw [zero_add,one_mul,show combine minus i 0 = i by simp [combine]]
    apply stop
    have h := pop_ok (α:=α) a (marks i::p) (marks 0) r
    rw [show (marks 0).tail = marks 0 from rfl,duo_eq] at h
    have q := pull_ok (α:=α) a (marks i::p) r false
    rw [duo_tail,duo_tail] at q
    unfold drainStep
    refine chain h (first q (done_ok _ _ _)) ?_
    simp only [regCost,bound,cost,bank_cons,List.length_cons,List.length_append,plen,marks_len]
    omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm _ (regCost B)]
    have h := pop_ok (α:=α) a (marks i::p) (marks (k+1)) r
    rw [show (marks (k+1)).tail = marks k from rfl,duo_eq,duo_eq] at h
    cases minus with
    | false =>
      rw [show combine false i (k+1) = combine false (i+1) k by simp [combine];omega]
      refine again (drainStep false p.length) (xs:=[]) (t:=()) ?_ (ih (i+1) (by omega))
      unfold drainStep
      refine chain h (first (push_ok a [] (marks i) (bank p ++ (pack (marks k) ++ r)) true)
        (done_ok _ _ _)) ?_
      simp only [regCost,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,
        List.length_cons,List.length_append,plen,marks_len]
      omega
    | true =>
      rw [show combine true i (k+1) = combine true (i-1) k by simp [combine];omega]
      refine again (drainStep true p.length) (xs:=[]) (t:=()) ?_ (ih (i-1) (by omega))
      have q := pop_ok (α:=α) a [] (marks i) (bank p ++ (pack (marks k) ++ r))
      rw [show (marks i).tail = marks (i-1) by cases i <;> rfl] at q
      unfold drainStep
      refine chain h (first q (done_ok _ _ _)) ?_
      simp only [regCost,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,
        List.length_cons,List.length_append,plen,marks_len]
      omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
