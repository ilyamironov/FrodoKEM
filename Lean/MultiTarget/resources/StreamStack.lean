import StreamShift
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
abbrev Bits := List Bool

def pack : Bits → Bits
  | [] => [false]
  | b::r => true::b::pack r

def bank (p : List Bits) := p.flatMap pack

@[simp] theorem plen (l : Bits) : (pack l).length = 2*l.length+1 := by
  induction l <;> simp [pack, *]; omega

@[simp] theorem bank_cons (a : Bits) (p : List Bits) :
    bank (a::p) = pack a ++ bank p := rfl

@[simp] theorem bank_app (p q : List Bits) :
    bank (p ++ q) = bank p ++ bank q := List.flatMap_append

def skipStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (one fun _ w => ⟨w,.stay,.right,w,none⟩).bind fun x =>
    if x = some true then one fun _ w => ⟨Sum.inl (),.stay,.right,w,none⟩
    else done (.inr ())

theorem skip_ok (i : Tape) (l x r : Bits) :
    (loop skipStep () (α:=α)).OK i (pos l (pack x ++ r)) ()
      i (pos ((pack x).reverse ++ l) r) [] ((pack x).length+1) := by
  induction x generalizing l with
  | nil =>
    refine stop skipStep (m:=1+1) ?_
    unfold skipStep
    refine first (x:=some false) (j:=i) (v:=pos (false::l) r) ?_ ?_
    · exact single _ _ _ ⟨some false,.stay,.right,some false,none⟩ rfl
    · exact done_ok _ _ _
  | cons b x ih =>
    simp only [pack,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show (pack x).length+1+1+1 = (1+1)+((pack x).length+1) by omega]
    refine again skipStep (xs:=[]) (t:=()) ?_ (ih (b::true::l))
    unfold skipStep
    refine first (x:=some true) (j:=i) (v:=pos (true::l) (b::(pack x ++ r))) ?_ ?_
    · exact single _ _ _ ⟨some true,.stay,.right,some true,none⟩ rfl
    · exact single _ _ _ ⟨Sum.inl (),.stay,.right,some b,none⟩ rfl

def seek : ℕ → Box α Unit
  | 0 => done ()
  | n+1 => (loop skipStep ()).bind fun _ => seek n

theorem seek_ok (i : Tape) (l : Bits) (p : List Bits) (r : Bits) :
    (seek p.length (α:=α)).OK i (pos l (bank p ++ r)) ()
      i (pos ((bank p).reverse ++ l) r) [] ((bank p).length+p.length+1) := by
  induction p generalizing l with
  | nil => exact done_ok _ _ _
  | cons b p ih =>
    rw [List.length_cons,seek,bank_cons,List.append_assoc,List.reverse_append,List.append_assoc]
    exact chain (skip_ok i l b (bank p ++ r)) (ih ((pack b).reverse ++ l)) (by simp;omega)

def home (p : List Bits) (r : Bits) := pos [] (bank p ++ r)
def add (j : ℕ) (b : Bool) : Box α Unit := (seek j).bind fun _ => put b
def pull (j : ℕ) : Box α Bool :=
  (seek j).bind fun _ =>
  (one fun _ w => ⟨w.getD false,.stay,.stay,w,none⟩).bind fun b =>
    discard.bind fun _ => done b

def cost (p : List Bits) (r : Bits) := 10*((bank p).length+p.length+r.length+1)

theorem add_ok (i : Tape) (p : List Bits) (r : Bits) (b : Bool) :
    (add p.length b (α:=α)).OK i (home p r) () i (home p (b::r)) [] (cost p r) := by
  have h := seek_ok (α:=α) i [] p r
  rw [List.append_nil] at h
  have g := put_ok (α:=α) i (bank p).reverse r b
  rw [List.reverse_reverse] at g
  unfold add
  exact chain h g (by simp [cost];omega)

theorem pull_ok (i : Tape) (p : List Bits) (r : Bits) (b : Bool) :
    (pull p.length (α:=α)).OK i (home p (b::r)) b i (home p r) [] (cost p r) := by
  have h := seek_ok (α:=α) i [] p (b::r)
  rw [List.append_nil] at h
  have g := discard_ok (α:=α) i (bank p).reverse r b
  rw [List.reverse_reverse] at g
  unfold pull
  refine chain (n:=1+(((bank p).reverse.length + 4*r.length + 4)+1)) h ?_ ?_
  · refine first (x:=b) (j:=i) (v:=pos (bank p).reverse (b::r)) (m:=1) ?_ (first g (done_ok _ _ _))
    exact single _ _ _ ⟨b,.stay,.stay,some b,none⟩ rfl
  · simp [cost];omega

def push (j : ℕ) (b : Bool) : Box α Unit := (add j b).bind fun _ => add j true
def pop (j : ℕ) : Box α Cell := (pull j).bind fun t =>
  if t then (pull j).bind fun b => done (some b)
  else (add j false).bind fun _ => done none

def frame (p : List Bits) (x r : Bits) := home p (pack x ++ r)
def bound (p : List Bits) (x r : Bits) := 100*((bank p).length+p.length+x.length+r.length+1)

theorem push_ok (i : Tape) (p : List Bits) (x r : Bits) (a : Bool) :
    (push p.length a (α:=α)).OK i (frame p x r) () i (frame p (a::x) r) [] (bound p x r) := by
  unfold push
  exact chain (add_ok i p (pack x ++ r) a) (add_ok i p (a::pack x ++ r) true)
    (by simp [bound,cost];omega)

theorem pop_ok (i : Tape) (p : List Bits) (x r : Bits) :
    (pop p.length (α:=α)).OK i (frame p x r) x.head? i (frame p x.tail r) [] (bound p x r) := by
  unfold pop
  cases x with
  | nil =>
    refine chain (n:=cost p r + 1) (pull_ok i p r false) ?_ ?_
    · exact first (add_ok i p r false) (done_ok _ _ _)
    · simp [bound,cost];omega
  | cons a x =>
    refine chain (n:=cost p (pack x ++ r) + 1) (pull_ok i p (a::pack x ++ r) true) ?_ ?_
    · exact first (pull_ok i p (pack x ++ r) a) (done_ok _ _ _)
    · simp [bound,cost];omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
