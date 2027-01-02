import StreamCore

/-! Trace-checked bit insertion and deletion at the work head, followed by
return to the beginning of the work string. The input head stays put. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {i j l w v z : Tape} {x : γ} {y : δ} {xs ys : List α} {m n t : ℕ}

theorem first [Fintype γ] {a : Box α γ} {b : γ → Box α δ}
    (h : a.OK i w x j v [] m) (h' : (b x).OK j v y l z ys n) :
    (a.bind b).OK i w y l z ys (m+n) := seq h h'

theorem chain [Fintype γ] {a : Box α γ} {b : γ → Box α δ}
    (h : a.OK i w x j v [] m) (h' : (b x).OK j v y l z ys n) (le : m+n ≤ t) :
    (a.bind b).OK i w y l z ys t := (first h h').weaken le

def prev : Box α Unit :=
  one (fun _ w => ⟨(),.stay,.left,w,none⟩)

def right : Box α Unit :=
  one (fun _ w => ⟨(),.stay,.right,w,none⟩)

theorem right_ok (i w : Tape) :
    (right (α:=α)).OK i w () i (shift w .right) [] 1 :=
  single _ _ _ ⟨(),.stay,.right,w.head,none⟩ rfl

theorem prev_ok (i w : Tape) :
    (prev (α:=α)).OK i w () i (shift w .left) [] 1 :=
  single _ _ _ ⟨(),.stay,.left,w.head,none⟩ rfl

def rewindStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  one fun _ w => match w with
    | some b => ⟨.inl (),.stay,.left,some b,none⟩
    | none => ⟨.inr (),.stay,.right,none,none⟩

def rewind : Box α Unit := loop rewindStep ()

theorem rewind_ok (i : Tape) (l r : List Bool) :
    (rewind (α:=α)).OK i (back l r) () i (pos [] (l.reverse ++ r)) [] (l.length+1) := by
  induction l generalizing r with
  | nil =>
    apply stop
    exact single _ _ _ ⟨Sum.inr (),.stay,.right,none,none⟩ rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show l.length + 1 + 1 = 1 + (l.length + 1) by omega]
    refine again rewindStep (xs:=[]) (t:=()) ?_ (ih (a :: r))
    exact single _ _ _ ⟨Sum.inl (),.stay,.left,some a,none⟩ rfl

def putStep (a : Bool) : Box α (Bool ⊕ Unit) :=
  one fun _ w => match w with
    | some b => ⟨.inl b,.stay,.right,some a,none⟩
    | none => ⟨.inr (),.stay,.stay,some a,none⟩

theorem putStep_ok (i : Tape) (l r : List Bool) (a : Bool) :
    (loop putStep a (α:=α)).OK i (pos l r) () i (back ((a::r).reverse ++ l) []) [] (r.length+1) := by
  induction r generalizing l a with
  | nil =>
    apply stop
    exact single _ _ _ ⟨Sum.inr (),.stay,.stay,some a,none⟩ rfl
  | cons b r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show r.length + 1 + 1 = 1 + (r.length + 1) by omega]
    refine again putStep (xs:=[]) (t:=b) ?_ (ih (a :: l) b)
    exact single _ _ _ ⟨Sum.inl b,.stay,.right,some a,none⟩ rfl

def put (a : Bool) : Box α Unit := (loop putStep a).bind fun _ => rewind

theorem put_ok (i : Tape) (l r : List Bool) (a : Bool) :
    (put (α:=α) a).OK i (pos l r) () i (pos [] (l.reverse ++ a::r)) []
      (l.length+2*r.length+3) := by
  have h := rewind_ok (α:=α) i ((a::r).reverse ++ l) []
  simp only [List.reverse_append,List.reverse_reverse,List.append_nil] at h
  exact chain (putStep_ok i l r a) h (by simp;omega)

def discardStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (one fun _ w => ⟨w,.stay,.left,w,none⟩).bind fun w =>
    match w with
    | none => one fun _ _ => ⟨.inr (),.stay,.left,none,none⟩
    | some a =>
      (one fun _ _ => ⟨(),.stay,.right,some a,none⟩).bind fun _ =>
      one fun _ q => ⟨.inl (),.stay,.right,q,none⟩

theorem discardStep_ok (i : Tape) (l r : List Bool) (a : Bool) :
    (loop discardStep () (α:=α)).OK i (pos (a::l) r) () i (back (r.reverse ++ l) []) []
      (3*r.length+2) := by
  induction r generalizing l a with
  | nil =>
    refine stop discardStep (m:=1+1) ?_
    unfold discardStep
    refine first (x:=none) (j:=i) (v:=pos l [a]) ?_ ?_
    · exact single _ _ _ ⟨none,.stay,.left,none,none⟩ rfl
    · exact single _ _ _ ⟨Sum.inr (),.stay,.left,none,none⟩ rfl
  | cons b r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(r.length+1)+2 = (1+(1+1))+(3*r.length+2) by omega]
    refine again discardStep (xs:=[]) (t:=()) ?_ (ih (b::l) b)
    unfold discardStep
    refine first (x:=some b) (j:=i) (v:=pos l (a::b::r)) ?_ ?_
    · exact single _ _ _ ⟨some b,.stay,.left,some b,none⟩ rfl
    refine first (x:=()) (j:=i) (v:=pos (b::l) (b::r)) ?_ ?_
    · exact single _ _ _ ⟨(),.stay,.right,some b,none⟩ rfl
    · exact single _ _ _ ⟨Sum.inl (),.stay,.right,some b,none⟩ rfl

def discard : Box α Unit :=
  right.bind fun _ => (loop discardStep ()).bind fun _ => rewind

theorem discard_ok (i : Tape) (l r : List Bool) (a : Bool) :
    (discard (α:=α)).OK i (pos l (a::r)) () i (pos [] (l.reverse ++ r)) []
      (l.length+4*r.length+4) := by
  have h := rewind_ok (α:=α) i (r.reverse ++ l) []
  simp only [List.reverse_append,List.reverse_reverse,List.append_nil] at h
  unfold discard
  refine chain (right_ok i (pos l (a::r))) (first (discardStep_ok i l r a) h) ?_
  simp; omega
end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
