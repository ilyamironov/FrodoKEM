import PackedPrintCost
import StreamBit

/-! A field reader on the external bit tape. It advances at most one cell
per transition, reuses a fixed-size field loop, and restores both heads.
A truncated field or a missing field also terminates and leaves no marks. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 8000

namespace Box

def fieldCell (send : Bool) : Box Bool Unit :=
  one fun u w => ⟨(),if u.isSome then .right else .stay,.stay,w,if send then u else none⟩

def fieldWalk (send : Bool) : ℕ → Box Bool Unit
  | 0 => done ()
  | k+1 => (fieldCell send).bind fun _ => fieldWalk send k

theorem fieldWalk_states (send : Bool) (k : ℕ) : (fieldWalk send k).states = k+1 := by
  induction k with
  | zero => exact states_done _
  | succ k ih => rw [fieldWalk,states_seq,fieldCell,states_one,ih];omega

theorem fieldWalk_ok (send : Bool) (k : ℕ) (l xs : Bits) (w : Tape) :
    (fieldWalk send k).OK (pos l xs) w () (pos ((xs.take k).reverse ++ l) (xs.drop k))
      w (if send then xs.take k else []) (k+1) := by
  induction k generalizing l xs with
  | zero =>
    simp only [List.take_zero,List.reverse_nil,List.nil_append,List.drop_zero,ite_self]
    exact done_ok _ _ _
  | succ k ih =>
    rw [fieldWalk,Nat.add_comm (k+1) 1]
    cases xs with
    | nil =>
      have t := ih l []
      simp only [List.take_nil,List.reverse_nil,List.nil_append,List.drop_nil,ite_self] at t ⊢
      refine first (x:=()) ?_ t
      exact single _ _ _ ⟨(),.stay,.stay,w.head,none⟩ (by cases send <;> rfl)
    | cons b xs =>
      have t := ih (b::l) xs
      rw [List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      cases send with
      | false =>
        refine first (x:=()) ?_ t
        exact single _ _ _ ⟨(),.right,.stay,w.head,none⟩ rfl
      | true =>
        change (bind _ _).OK _ _ _ _ _ ([b] ++ xs.take k) _
        refine seq (x:=()) ?_ t
        exact single _ _ _ ⟨(),.right,.stay,w.head,some b⟩ rfl

def fieldStep (m : ℕ) (_ : Unit) : Box Bool (Unit ⊕ Unit) :=
  (pop 0).bind fun v =>
    if v.isSome then (fieldWalk false m).bind fun _ => done (.inl ())
    else (pull 0).bind fun _ => (fieldWalk true m).bind fun _ => recover.bind fun _ => done (.inr ())

def fieldUnit (m B : ℕ) := 500*(B+m+1)

theorem fieldStep_ok (m : ℕ) (l xs r : Bits) (k B : ℕ)
    (le : l.length+k*m+2*k+1+r.length ≤ B) :
    (loop (fieldStep m) ()).OK (pos l xs) (frame [] (marks k) r) ()
      (pos [] (l.reverse ++ xs)) (home [] r) ((xs.drop (k*m)).take m)
      ((k+1)*fieldUnit m B) := by
  induction k generalizing xs l with
  | zero =>
    rw [zero_mul,List.drop_zero,zero_add,one_mul]
    apply stop
    unfold fieldStep
    have t := fieldWalk_ok true m l xs (home [] r)
    have a := recover_ok (α:=Bool) ((xs.take m).reverse ++ l) (xs.drop m) (home [] r)
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc,List.take_append_drop] at a
    refine chain (pop_ok _ [] [] r) (first (n:=m+1+(((xs.take m).reverse ++ l).length+2+1)) (pull_ok _ [] r false) ?_) ?_
    · nth_rw 1 [← List.append_nil (xs.take m)]
      exact seq t (first a (done_ok _ _ _))
    · have := List.length_take_le m xs
      simp only [fieldUnit,bound,cost,show bank [] = [] from rfl,List.length_nil,
        List.length_append,List.length_reverse] at *
      omega
  | succ k ih =>
    rw [Nat.succ_mul] at le
    have b := List.length_take_le m xs
    have a := ih ((xs.take m).reverse ++ l) (xs.drop m) (by
      simp only [List.length_append,List.length_reverse];omega)
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc,List.take_append_drop,
      List.drop_drop,Nat.add_comm m] at a
    rw [Nat.succ_mul,Nat.succ_mul (k+1),Nat.add_comm _ (fieldUnit m B)]
    refine again (fieldStep m) (t:=()) (xs:=[]) ?_ a
    unfold fieldStep
    refine chain (pop_ok _ [] (true::marks k) r)
      (first (fieldWalk_ok false m l xs _) (done_ok _ _ _)) ?_
    simp only [fieldUnit,bound,show bank [] = [] from rfl,List.length_nil,List.length_cons,marks_len]
    omega

def fieldCost (n R k m : ℕ) :=
  k+(n+1+(k+1)*fieldUnit m (n+1+k*m+2*k+1+R))


def fieldTable (m : ℕ) :=
  (loop (α:=Bool) delimiterStep ()).states +
  ((pop (α:=Bool) 0).states + ((pull (α:=Bool) 0).states +
    2*(m+1+((recover (α:=Bool)).states+1)) + 2*(m+1+1)))

theorem fieldStep_states (m : ℕ) :
    (loop (α:=Bool) delimiterStep ()).states + (loop (fieldStep m) ()).states = fieldTable m := by
  unfold fieldTable
  congr 1
  simp only [states_loop,Fintype.sum_unique,fieldStep,states_bind,Fintype.sum_option,Fintype.sum_bool,
    Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,states_done,
    fieldWalk_states]
  omega

end Box

open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {val : ∀ n, X n → List ℕ → ℕ}

def Script.field (index : Counter input d val) (m : ℕ) :
    Script input d (fun n x ctx => ((input n x).drop (val n x ctx*m)).take m) where
  program := index.program.bind fun _ =>
    (loop delimiterStep ()).bind fun _ => loop (fieldStep m) ()
  time n R := fieldCost n R (index.time n R) m
  poly hR := by
    have k := index.poly hR
    have one := Poly.const 1
    have z := Poly.size.add one
    have B := (((z.add (k.mul (Poly.const m))).add ((Poly.const 2).mul k)).add one).add hR
    exact k.add (z.add ((k.add one).mul ((Poly.const 500).mul ((B.add (Poly.const m)).add one))))
  correct n x ctx r R e hR := by
    obtain ⟨le,h⟩ := index.correct (α:=Bool) n x ctx r R e hR
    let k := index.time n R
    let B := n+1+k*m+2*k+1+R
    have u := delimiter_ok (α:=Bool) [] (input n x) n (frame [] (marks (val n x ctx)) (store ctx r))
    rw [List.append_nil] at u
    have g := fieldStep_ok m (false::marks n) (input n x) (store ctx r) (val n x ctx) B (by
      have mul := Nat.mul_le_mul_right m le
      simp only [List.length_cons,marks_len,B,k]
      omega)
    rw [List.reverse_cons,show (marks n).reverse = marks n from List.reverse_replicate,
      List.append_assoc,List.singleton_append] at g
    exact first h (first u (g.weaken (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))))

theorem Script.field_states (index : Counter input d val) (m : ℕ) :
    (Script.field index m).states = (index.program (α:=Bool)).states + fieldTable m := by
  unfold Script.states Script.field
  dsimp only
  rw [states_seq,states_seq,fieldStep_states]

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
