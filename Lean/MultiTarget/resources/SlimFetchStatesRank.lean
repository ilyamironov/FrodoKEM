import PackedPrintCost
import SlimAlphabet

/-! Read a prefix with an unshared finite control. The rank consists
of true marks, so only the true branch needs the recursive subroutine.
Duplicating it for both nonblank symbols would double the state table
at every rank. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def readMarks : (m : ℕ) → Box α (Fin (m+1))
  | 0 => (pull 0).bind fun _ => done 0
  | m+1 => (pop 0).bind fun u =>
    if u = some true then (readMarks m).bind fun x => done x.succ
    else (pull 0).bind fun _ => done 0

theorem readMarks_ok (a : Tape) (n m B : ℕ) (r : Bits) (h : n ≤ m) (le : m+r.length ≤ B) :
    (readMarks m (α:=α)).OK a (frame [] (marks n) r) ⟨n,Nat.lt_succ_of_le h⟩
      a (home [] r) [] ((m+1)*rankCost B) := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [show (0+1)*rankCost B = rankCost B by simp,readMarks]
    exact chain (pull_ok a [] r false) (done_ok _ _ _) (by simp [cost,rankCost,bank];omega)
  | succ m ih =>
    rw [readMarks,Nat.succ_mul]
    cases n with
    | zero =>
      refine chain (pop_ok a [] [] r) (first (pull_ok a [] r false) (done_ok _ _ _)) ?_
      simp only [bound,cost,show bank [] = [] from rfl,List.length_nil,rankCost]
      omega
    | succ n =>
      refine chain (pop_ok a [] (true::marks n) r)
        (first (ih n (by omega) (by omega)) (done_ok _ _ _)) ?_
      simp only [bound,show bank [] = [] from rfl,List.length_nil,List.length_cons,marks_len,rankCost]
      omega

variable [Fintype β]
def decodeMarks : Box α (Option β) :=
  (pop 0).bind fun u =>
    if u = some false then (readMarks (Fintype.card β)).bind fun x => done (unrank x)
    else erase.bind fun _ => done none

theorem decodeMarks_ok (a : Tape) (k B : ℕ) (xs : List β) (r : Bits)
    (le : 2*(k+Fintype.card β)+1+r.length ≤ B) :
    (decodeMarks (α:=α)).OK a (frame [] (record k xs) r) xs.reverse[k]? a (home [] r) [] (decodeCost B) := by
  have sq : B+1 ≤ (B+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
  have g := Nat.mul_le_mul_right (1000*(B+1)) (show Fintype.card β+1 ≤ B+1 by omega)
  rw [Nat.mul_left_comm (B+1)] at g
  unfold record decodeMarks
  cases e : xs.reverse[k]? with
  | some b =>
    have h : rank b ≤ Fintype.card β := (Fintype.equivFin β b).isLt.le
    have eq : unrank (β:=β) ⟨rank b,Nat.lt_succ_of_le h⟩ = some b := by
      unfold unrank
      rw [dite_eq_left (show rank b < Fintype.card β from (Fintype.equivFin β b).isLt)]
      exact congrArg some ((Fintype.equivFin β).symm_apply_apply b)
    apply chain (pop_ok a [] (false::marks (rank b)) r)
    · apply first (readMarks_ok a _ _ B r h (by omega))
      rw [eq]
      exact done_ok _ _ _
    · simp only [bound,rankCost,show bank [] = [] from rfl,List.length_nil,List.length_cons,
        marks_len,decodeCost,Nat.mul_assoc]
      omega
  | none =>
    have h (j : ℕ) (hj : j ≤ k) :
        ((pop 0).bind fun u => if u = some false then
          (readMarks (Fintype.card β)).bind fun x => done (unrank x)
        else erase.bind fun _ => done none : Box α (Option β)).OK a (frame [] (marks j) r)
          none a (home [] r) [] (decodeCost B) := by
      have t := erase_ok (α:=α) a (marks j).tail r B (by simp;omega)
      have v := Nat.mul_le_mul_right (50*(B+1)) (show (marks j).tail.length+1 ≤ B+1 by simp;omega)
      rw [Nat.mul_left_comm (B+1)] at v
      apply chain (pop_ok a [] (marks j) r)
      · rw [ite_eq_right (show (marks j).head? ≠ some false by cases j <;> simp [marks,List.replicate_succ])]
        exact first t (done_ok _ _ _)
      · simp only [bound,show bank [] = [] from rfl,List.length_nil,marks_len,decodeCost,Nat.mul_assoc]
        omega
    exact h _ (Nat.sub_le _ _)

end Box

open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} [Fintype γ]

def Read.slimPrefix {u : ℕ → ℕ} (g : Unary u) (s : ℕ)
    {Y : ℕ → Type} {src : ∀ n, Y n → Bits} {out : ∀ n, Y n → List γ}
    (a : Uniform src out) (proj : ∀ n, X n → Y n)
    (len : ∀ n x, (src n (proj n x)).length = s*u n)
    (pref : ∀ n x, ∃ ys, input n x = src n (proj n x) ++ ys)
    {val : ∀ n, X n → List ℕ → ℕ} (index : Counter input d val) :
    Read input d (fun n x ctx => (out n (proj n x))[val n x ctx]?) where
  program := index.program.bind fun _ =>
    (copyRun g.machine s a.machine Box.select).bind fun _ => decodeMarks
  time n R := readCost n (g.time n) (a.time n)
    (readSize s n (g.time n) (u n) (a.time n) R (index.time n R) (Fintype.card γ)) (index.time n R)
  poly hR := by
    have b := reserve_poly s g.polynomial (unary_poly g) a.polynomial hR
    have j := index.poly hR
    exact readCost_poly g.polynomial a.polynomial
      ((b.add ((Poly.const 2).mul (j.add (Poly.const (Fintype.card γ))))).add (Poly.const 1)) j
  correct := by
    intro α n x ctx r R e hR
    obtain ⟨ys,eq⟩ := pref n x
    obtain ⟨hidx,idx⟩ := index.correct (α:=α) n x ctx r R e hR
    rw [eq] at idx ⊢
    let k := val n x ctx
    let B := readSize s n (g.time n) (u n) (a.time n) R (index.time n R) (Fintype.card γ)
    let z := store ctx r
    let aux (xs : List γ) := pack (record k xs) ++ z
    have ez : record k ([] : List γ) = marks k := by simp [record]
    have sz (xs : List γ) : (aux xs).length ≤ 2*(k+Fintype.card γ)+1+z.length := by
      have := record_length k xs
      simp only [aux,List.length_append,plen]
      omega
    have le : n+2*(k+Fintype.card γ)+1+z.length+2*g.time n+2*s*g.time n+s+7+s*u n+2*a.time n ≤ B := by
      unfold B readSize reserve z k
      omega
    have ee := sz []
    have q := copyRun_ok (α:=α) g s a.machine Box.select (fun _ => []) aux
      n (src n (proj n x)) ys (out n (proj n x)) (a.time n) B (len n x) (by omega)
      (by rw [len];omega) (fun xs _ => (sz xs).trans (by omega))
      (fun b xs p _ ep hp => select_ok _ b k B xs p z ep hp (by omega)) (a.generates n (proj n x))
    have flat (l : List γ) : l.flatMap (fun _ => ([] : List α)) = [] := by
      induction l <;> simp [*]
    simp only [aux,flat,ez] at q
    have j := decodeMarks_ok (α:=α) (Routine.home n (src n (proj n x) ++ ys)) k B
      (out n (proj n x)).reverse z (by omega)
    rw [List.reverse_reverse] at j
    exact first idx (first q j)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
