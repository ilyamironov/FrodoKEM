import StreamClear
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def inputStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  one fun u w => match u with
    | some _ => ⟨.inl (),.left,.stay,w,none⟩
    | none => ⟨.inr (),.right,.stay,w,none⟩

def recover : Box α Unit :=
  (one fun _ w => ⟨(),.left,.stay,w,none⟩).bind fun _ => loop inputStep ()

theorem inputStep_ok (l r : Bits) (w : Tape) :
    (loop inputStep () (α:=α)).OK (back l r) w () (pos [] (l.reverse ++ r)) w [] (l.length+1) := by
  induction l generalizing r with
  | nil =>
    apply stop
    exact single _ _ _ ⟨Sum.inr (),.right,.stay,w.head,none⟩ rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show l.length + 1 + 1 = 1 + (l.length + 1) by omega]
    refine again inputStep (xs:=[]) (t:=()) ?_ (ih (a :: r))
    exact single _ _ _ ⟨Sum.inl (),.left,.stay,w.head,none⟩ rfl

theorem recover_ok (l r : Bits) (w : Tape) :
    (recover (α:=α)).OK (pos l r) w () (pos [] (l.reverse ++ r)) w [] (l.length+2) := by
  unfold recover
  refine chain (x:=()) (j:=back l r) (v:=w) (m:=1) ?_ (inputStep_ok l r w) ?_
  · cases r <;> exact single _ _ _ ⟨(),.left,.stay,w.head,none⟩ rfl
  · omega

def readRight : Box α Cell := one fun u w => ⟨u,.right,.stay,w,none⟩

theorem readRight_ok (l r : Bits) (a : Bool) (w : Tape) :
    (readRight (α:=α)).OK (pos l (a::r)) w (some a) (pos (a::l) r) w [] 1 :=
  single _ _ _ ⟨some a,.right,.stay,w.head,none⟩ rfl

def sizeStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  readRight.bind fun u =>
    if u = some true then (shove 0 (some true)).bind fun _ => done (.inl ())
    else done (.inr ())

def primed (x r : Bits) := frame [] (cells (x.map some)) r

theorem size_ok (l xs ys r : Bits) (n B : ℕ) (le : xs.length+n+r.length ≤ B) :
    (loop sizeStep () (α:=α)).OK (pos l (List.replicate n true ++ false::ys))
      (primed xs r) () (pos (false::(List.replicate n true ++ l)) ys)
      (primed (List.replicate n true ++ xs) r) [] (n*(1000*(B+1))+2) := by
  induction n generalizing l xs with
  | zero =>
    rw [zero_mul]
    apply stop
    unfold sizeStep
    exact first (m:=1) (n:=1) (readRight_ok l ys false _) (done_ok _ _ _)
  | succ n ih =>
    have rep (l : Bits) : List.replicate (n+1) true ++ l =
        List.replicate n true ++ true::l := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [rep l,rep xs,List.replicate_succ,List.cons_append,Nat.succ_mul,Nat.add_right_comm,
      Nat.add_comm _ (1000*(B+1))]
    refine again sizeStep (xs:=[]) (t:=()) ?_ (ih (true::l) (true::xs) (by simp;omega))
    unfold sizeStep
    exact chain (readRight_ok l _ true _)
      (first (shove_ok _ [] (xs.map some) r (some true)) (done_ok _ _ _))
      (by simp [price,bank];omega)

def prepare : Box α Cell :=
  (add 1 false).bind fun _ =>
  (add 1 false).bind fun _ =>
  (shove 0 (some false)).bind fun _ =>
  (loop sizeStep ()).bind fun _ =>
  recover.bind fun _ =>
  (takeCell 0).bind fun u =>
  (add 0 false).bind fun _ => done u

def prepCost (n B : ℕ) := n*(1000*(B+1))+10000*(B+1)


theorem prepare_ok [Fintype β] (m : Machine β) (xs ys r : Bits) (n B : ℕ)
    (le : n+xs.length+r.length+3 ≤ B) :
    (prepare (α:=α)).OK (Routine.home n ys) (primed xs r) (m.init n xs).input.head
      (Routine.home n ys) (layout (m.init n xs) r) [] (prepCost n B) := by
  let l := List.replicate n true ++ false::xs
  let v := false::false::r
  let x := cells (xs.map some)
  have e₁ := cells_le (xs.map some)
  have e₂ := cells_le (l.map some).tail
  have ll : l.length = n+1+xs.length := by simp [l];omega
  rw [List.length_map] at e₁
  rw [List.length_tail,List.length_map] at e₂
  have h := size_ok (α:=α) [] (false::xs) ys v n B (by simp [v];omega)
  rw [List.append_nil] at h
  have g := recover_ok (α:=α) (false::List.replicate n true) ys (primed l v)
  rw [List.reverse_cons,List.reverse_replicate,List.append_assoc,List.singleton_append] at g
  have eq : Tape.load l = ⟨[],(l.map some).head?.join,(l.map some).tail⟩ := by cases l <;> rfl
  have a := add_ok (α:=α) (Routine.home n ys) [x] r false
  have b := add_ok (α:=α) (Routine.home n ys) [x] (false::r) false
  have single (t : Bits) : home [x] t = frame [] x t := home_snoc [] x t
  simp only [single] at a b
  have d := shove_ok (α:=α) (Routine.home n ys) [] (xs.map some) v (some false)
  have t := takeCell_ok (α:=α) (Routine.home n ys) [] (l.map some) v
  have j := add_ok (α:=α) (Routine.home n ys) [] (pack (cells (l.map some).tail) ++ v) false
  unfold prepare
  change Box.OK _ _ _ (Tape.load l).head _ (layout ⟨some m.start,Tape.load l,Tape.blank,([] : List β)⟩ r) [] (prepCost n B)
  rw [eq]
  simp only [layout,home,tapes,sides,bank_app,bank_cons,show bank [] = [] from rfl,List.append_nil,List.append_assoc]
  refine chain a (first b (first d (first h (first g (first t (first j (done_ok _ _ _)))))))
    ?_
  simp only [prepCost,cost,price,bank_cons,show bank [] = [] from rfl,List.length_append,
          List.length_nil,plen,List.length_cons,List.length_map,List.length_replicate,x,v,ll]
  omega

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
