import StreamCount

/-! Bounded copying of an exact prefix of the public data. The counter
is consumed, the rest of the public tape is never treated as source data,
and the real input head returns to the unary size prefix. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def delimiterStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  one fun u w => ⟨if u = some true then .inl () else .inr (),.right,.stay,w,none⟩

theorem delimiter_ok (l ys : Bits) (n : ℕ) (w : Tape) :
    (loop delimiterStep () (α:=α)).OK (pos l (marks n ++ false::ys)) w ()
      (pos (false::(marks n ++ l)) ys) w [] (n+1) := by
  induction n generalizing l with
  | zero =>
    apply stop
    exact single _ _ _ ⟨Sum.inr (),.right,.stay,w.head,none⟩ rfl
  | succ n ih =>
    have e : marks (n+1) ++ l = marks n ++ true::l := by
      unfold marks
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [e,show n+1+1=1+(n+1) by omega]
    refine again delimiterStep (xs:=[]) (t:=()) ?_ (ih (true::l))
    exact single _ _ _ ⟨Sum.inl (),.right,.stay,w.head,none⟩ rfl

def consumeStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 0).bind fun u =>
    if u.isSome then
      readRight.bind fun a => (push 1 (a.getD false)).bind fun _ => done (.inl ())
    else (pull 0).bind fun _ => done (.inr ())

def pair (x y r : Bits) := frame [] x (pack y ++ r)

theorem consume_ok (l xs ys z r : Bits) (B : ℕ) (le : xs.length+z.length+r.length ≤ B) :
    (loop consumeStep () (α:=α)).OK (pos l (xs ++ ys)) (pair (marks xs.length) z r) ()
      (pos (xs.reverse ++ l) ys) (frame [] (xs.reverse ++ z) r) []
      ((xs.length+1)*(1000*(B+1))) := by
  induction xs generalizing l z with
  | nil =>
    rw [List.length_nil,zero_add,one_mul]
    apply stop
    unfold consumeStep
    exact chain (pop_ok _ [] [] (pack z ++ r))
      (first (pull_ok _ [] (pack z ++ r) false) (done_ok _ _ _))
      (by simp [bound,cost,bank];omega)
  | cons b xs ih =>
    simp only [List.length_cons] at le
    rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append,
      List.length_cons,Nat.succ_mul,Nat.add_comm _ (1000*(B+1))]
    refine again consumeStep (xs:=[]) (t:=()) ?_ (ih (b::l) (b::z) (by simp;omega))
    have h := push_ok (α:=α) (pos (b::l) (xs ++ ys)) [marks xs.length] z r b
    have e (t : Bits) : frame [marks xs.length] t r = pair (marks xs.length) t r :=
      frame_snoc [] _ _ _
    rw [e,e] at h
    unfold consumeStep
    refine chain (pop_ok _ [] (true::marks xs.length) (pack z ++ r))
      (first (readRight_ok l (xs ++ ys) b _) (first h (done_ok _ _ _))) ?_
    simp only [bound,bank_cons,show bank [] = [] from rfl,List.length_nil,List.length_append,
      List.length_cons,plen,marks_len]
    omega

def convertStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 0).bind fun u => match u with
    | none => (pull 0).bind fun _ => done (.inr ())
    | some b => (shove 1 (some b)).bind fun _ => done (.inl ())

theorem convert_ok (i : Tape) (xs z r : Bits) (B : ℕ) (le : xs.length+z.length+r.length ≤ B) :
    (loop convertStep () (α:=α)).OK i (pair xs (cells (z.map some)) r) ()
      i (primed (xs.reverse ++ z) r) [] ((xs.length+1)*(3000*(B+1))) := by
  induction xs generalizing z with
  | nil =>
    rw [List.length_nil,zero_add,one_mul]
    apply stop
    unfold convertStep
    have e := cells_le (z.map some)
    rw [List.length_map] at e
    exact chain (pop_ok _ [] [] (pack (cells (z.map some)) ++ r))
      (first (pull_ok _ [] (pack (cells (z.map some)) ++ r) false) (done_ok _ _ _))
      (by simp [bound,cost,bank];omega)
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    refine again convertStep (xs:=[]) (t:=()) ?_ (ih (b::z) (by simp at le ⊢;omega))
    have h := shove_ok (α:=α) i [xs] (z.map some) r (some b)
    have e (t : Bits) : frame [xs] t r = pair xs t r := frame_snoc [] _ _ _
    rw [e,e] at h
    unfold convertStep
    refine chain (pop_ok i [] (b::xs) (pack (cells (z.map some)) ++ r))
      (first h (done_ok _ _ _)) ?_
    have v := cells_le (z.map some)
    rw [List.length_map] at v
    simp only [bound,price,bank_cons,show bank [] = [] from rfl,List.length_nil,List.length_append,
      List.length_cons,plen,List.length_map] at le ⊢
    omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
