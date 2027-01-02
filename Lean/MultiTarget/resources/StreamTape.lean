import StreamStack

/-! Virtual tapes have two stacks each. Heads live in finite control, so
even a blank inside a previously visited interval survives a round trip. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}

def cells : List Cell → Bits
  | [] => []
  | none::l => false :: cells l
  | some b::l => true :: b :: cells l

theorem cells_le (l : List Cell) : (cells l).length ≤ 2*l.length := by
  induction l with
  | nil => exact le_rfl
  | cons b l h => cases b <;> simp [cells] <;> omega

def shove (j : ℕ) : Cell → Box α Unit
  | none => push j false
  | some b => (push j b).bind fun _ => push j true

def takeCell (j : ℕ) : Box α Cell :=
  (pop j).bind fun t => if t = some true then pop j else done none

def price (p : List Bits) (l : List Cell) (r : Bits) :=
  500*((bank p).length+p.length+l.length+r.length+1)

theorem shove_ok (i : Tape) (p : List Bits) (l : List Cell) (r : Bits) (a : Cell) :
    (shove p.length a (α:=α)).OK i (frame p (cells l) r) ()
      i (frame p (cells (a::l)) r) [] (price p l r) := by
  have h := cells_le l
  cases a with
  | none => exact (push_ok i p (cells l) r false).weaken (by unfold bound price; omega)
  | some b =>
    unfold shove
    exact chain (push_ok i p (cells l) r b) (push_ok i p (b::cells l) r true)
      (by simp only [price,bound,List.length_cons];omega)

theorem takeCell_ok (i : Tape) (p : List Bits) (l : List Cell) (r : Bits) :
    (takeCell p.length (α:=α)).OK i (frame p (cells l) r) (l.head?.join)
      i (frame p (cells l.tail) r) [] (price p l r) := by
  unfold takeCell
  apply chain (n:=200*(l.length+r.length+(bank p).length+p.length+1)) (pop_ok i p (cells l) r)
  · cases l with
    | nil => exact (done_ok _ _ _).weaken (n:=200*(0+r.length+(bank p).length+p.length+1)) (by omega)
    | cons a l =>
      cases a with
      | none => exact (done_ok _ _ _).weaken (n:=200*((l.length+1)+r.length+(bank p).length+p.length+1)) (by omega)
      | some b => exact (pop_ok i p (b::cells l) r).weaken (n:=200*((l.length+1)+r.length+(bank p).length+p.length+1)) (by have := cells_le l; simp [bound];omega)
  · have := cells_le l
    unfold price bound; omega

def travel (j : ℕ) (a : Cell) : Tape.Move → Box α Cell
  | .stay => done a
  | .left => (shove (j+1) a).bind fun _ => takeCell j
  | .right => (shove j a).bind fun _ => takeCell (j+1)

def sides (t : Tape) := [cells t.left,cells t.right]
def virtual (p : List Bits) (t : Tape) (r : Bits) := home p (bank (sides t) ++ r)
def travelCost (p : List Bits) (t : Tape) (r : Bits) :=
  6000*((bank p).length+p.length+t.cells+r.length+1)

theorem home_snoc (p : List Bits) (a r : Bits) :
    home (p ++ [a]) r = frame p a r := by simp [frame,home,show bank [] = [] from rfl]

theorem frame_snoc (p : List Bits) (a b r : Bits) :
    frame (p ++ [a]) b r = frame p a (pack b ++ r) := by
  unfold frame
  rw [home_snoc];rfl

theorem virtual_eq (p : List Bits) (t : Tape) (r : Bits) :
    virtual p t r = frame p (cells t.left) (pack (cells t.right) ++ r) := by
  simp [virtual,frame,sides,show bank [] = [] from rfl]

theorem travel_ok (i : Tape) (p : List Bits) (t : Tape) (r : Bits) (d : Tape.Move) :
    (travel p.length t.head d (α:=α)).OK i (virtual p t r) (t.move d).head
      i (virtual p (t.move d) r) [] (travelCost p t r) := by
  obtain ⟨l,a,s⟩ := t
  have h := cells_le l
  have g := cells_le s
  have h' := cells_le (a::l)
  have g' := cells_le (a::s)
  simp only [List.length_cons] at h' g'
  rw [virtual_eq,virtual_eq]
  cases d with
  | stay => exact (done_ok _ _ _).weaken (by unfold travelCost;omega)
  | left =>
    have hs := shove_ok (α:=α) i (p ++ [cells l]) s r a
    rw [frame_snoc,frame_snoc,List.length_append,List.length_singleton] at hs
    have e : (Tape.mk l a s).move .left = ⟨l.tail,l.head?.join,a::s⟩ := by cases l <;> rfl
    rw [e,travel]
    exact chain hs (takeCell_ok i p l (pack (cells (a::s)) ++ r))
      (by simp only [price,travelCost,Tape.cells,bank_app,bank_cons,List.length_append,
        List.length_singleton,plen,show bank [] = [] from rfl,List.length_nil]; omega)
  | right =>
    have hs := takeCell_ok (α:=α) i (p ++ [cells (a::l)]) s r
    rw [frame_snoc,frame_snoc,List.length_append,List.length_singleton] at hs
    have e : (Tape.mk l a s).move .right = ⟨a::l,s.head?.join,s.tail⟩ := by cases s <;> rfl
    rw [e,travel]
    exact chain (shove_ok i p l (pack (cells s) ++ r) a) hs
      (by simp only [price,travelCost,Tape.cells,bank_app,bank_cons,List.length_append,
        List.length_singleton,plen,show bank [] = [] from rfl,List.length_nil]; omega)

@[simp] theorem sides_len (t : Tape) : (bank (sides t)).length ≤ 4*t.cells := by
  have := cells_le t.left
  have := cells_le t.right
  simp only [sides,bank_cons,List.length_append,plen,show bank [] = [] from rfl,
    List.length_nil,Tape.cells]
  omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
