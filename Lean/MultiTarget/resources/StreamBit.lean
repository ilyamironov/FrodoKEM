import StreamAccess

/-! A bounded, nondestructive read on the external bit tape. An index
past the end of the input stops at the first blank and discards only
the temporary index. The cost never depends on the unseen suffix. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def peek : Box α Cell := one fun u w => ⟨u,.stay,.stay,w,none⟩

theorem peek_ok (i w : Tape) : (peek (α:=α)).OK i w i.head i w [] 1 :=
  single _ _ _ ⟨i.head,.stay,.stay,w.head,none⟩ rfl

def inspectStep (_ : Unit) : Box α (Unit ⊕ Cell) :=
  peek.bind fun u => match u with
    | none => erase.bind fun _ => recover.bind fun _ => done (.inr none)
    | some b => (pop 0).bind fun v =>
      if v.isSome then readRight.bind fun _ => done (.inl ())
      else (pull 0).bind fun _ => recover.bind fun _ => done (.inr (some b))

def inspectionCost (B : ℕ) := 500*(B+1)

theorem inspect_ok (l xs r : Bits) (k B : ℕ) (le : l.length+2*k+1+r.length ≤ B) :
    (loop inspectStep () (α:=α)).OK (pos l xs) (frame [] (marks k) r) xs[k]?
      (pos [] (l.reverse ++ xs)) (home [] r) [] ((k+1)*inspectionCost B) := by
  induction xs generalizing l k with
  | nil =>
    apply stop
    unfold inspectStep
    refine chain (peek_ok _ _)
      (first (erase_ok _ (marks k) r B (by simp;omega))
        (first (recover_ok l [] _) (done_ok _ _ _))) ?_
    rw [inspectionCost,marks_len,Nat.mul_left_comm (k+1) 50,Nat.mul_left_comm (k+1) 500]
    have v : B+1 ≤ (k+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  | cons b xs ih =>
    cases k with
    | zero =>
      rw [zero_add,one_mul]
      apply stop
      unfold inspectStep
      refine chain (peek_ok _ _) (first (pop_ok _ [] [] r)
        (first (pull_ok _ [] r false) (first (recover_ok l (b::xs) _) (done_ok _ _ _)))) ?_
      simp only [inspectionCost,bound,cost,show bank [] = [] from rfl,List.length_nil]
      omega
    | succ k =>
      have t := ih (b::l) k (by simp;omega)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at t
      rw [List.getElem?_cons_succ,Nat.succ_mul,Nat.add_comm _ (inspectionCost B)]
      refine again inspectStep (xs:=[]) (t:=()) ?_ t
      unfold inspectStep
      refine chain (peek_ok _ _) (first (pop_ok _ [] (true::marks k) r)
        (first (readRight_ok l xs b _) (done_ok _ _ _))) ?_
      simp only [inspectionCost,bound,show bank [] = [] from rfl,List.length_nil,List.length_cons,marks_len]
      omega

end Box

open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {val : ∀ n, X n → List ℕ → ℕ}

def Read.bit (index : Counter input d val) :
    Read input d (fun n x ctx => (input n x)[val n x ctx]?) where
  program := index.program.bind fun _ =>
    (loop delimiterStep ()).bind fun _ => loop inspectStep ()
  time n R :=
    let t := index.time n R
    t+(n+1+(t+1)*inspectionCost (n+2*t+2+R))
  poly hR := by
    have t := index.poly hR
    have e := Poly.const 1
    have b := ((Poly.size.add ((Poly.const 2).mul t)).add (Poly.const 2)).add hR
    exact t.add ((Poly.size.add e).add ((t.add e).mul ((Poly.const 500).mul (b.add e))))
  correct := by
    intro α n x ctx r R e hR
    obtain ⟨le,h⟩ := index.correct (α:=α) n x ctx r R e hR
    let t := index.time n R
    let B := n+2*t+2+R
    have a := delimiter_ok (α:=α) [] (input n x) n (frame [] (marks (val n x ctx)) (store ctx r))
    rw [List.append_nil] at a
    have j := inspect_ok (α:=α) (false::marks n) (input n x) (store ctx r) (val n x ctx) B
      (by simp only [marks_len,List.length_cons,B,t];omega)
    rw [List.reverse_cons,show (marks n).reverse = marks n from List.reverse_replicate,
      List.append_assoc,List.singleton_append] at j
    exact first h (first a (j.weaken (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))))

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
