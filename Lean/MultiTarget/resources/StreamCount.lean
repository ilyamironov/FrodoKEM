import StreamLoad

/-! Run an arbitrary unary size generator and leave an integer on a
new register. A constant multiplier is compiled into its output routine. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


abbrev Unary (u : ℕ → ℕ) :=
  Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (u n) true)

def marks (n : ℕ) : Bits := List.replicate n true
@[simp] theorem marks_len (n : ℕ) : (marks n).length = n := List.length_replicate

def many (j : ℕ) : ℕ → Box α Unit
  | 0 => done ()
  | k+1 => (push j true).bind fun _ => many j k

theorem many_ok (i : Tape) (p : List Bits) (m k B : ℕ) (r : Bits)
    (le : (bank p).length+p.length+m+k+r.length ≤ B) :
    (many p.length k (α:=α)).OK i (frame p (marks m) r) () i (frame p (marks (m+k)) r)
      [] (k*(100*(B+1))+1) := by
  induction k generalizing m with
  | zero => rw [zero_mul]; exact done_ok _ _ _
  | succ k ih =>
    rw [many,show m+(k+1) = m+1+k by omega,Nat.succ_mul,Nat.add_right_comm (k*(100*(B+1))),
      Nat.add_comm _ (100*(B+1))]
    exact first ((push_ok i p (marks m) r true).weaken (by simp [bound];omega))
      (ih (m+1) (by omega))

def findSize (m : Machine Bool) (s : ℕ) : Box α Unit :=
  (add 0 false).bind fun _ =>
  (add 0 false).bind fun _ =>
  prepare.bind fun h => execute m (fun _ => many 4 s) h

def countCost (n k B : ℕ) := 30*(B+1)+prepCost n B+execCost k B

theorem findSize_ok {u : ℕ → ℕ} (g : Unary u) (s n B : ℕ) (ys r : Bits)
    (le : n+r.length+2*g.time n+2*s*g.time n+s+5 ≤ B) :
    (findSize g.machine s (α:=α)).OK (Routine.home n ys) (home [] r) ()
      (Routine.home n ys) (frame [] (marks (s*u n)) r) [] (countCost n (g.time n) B) := by
  let aux (xs : List Bool) := pack (marks (s*xs.length)) ++ r
  let i := Routine.home n ys
  let cb (_ : Bool) := many (α:=α) 4 s
  have size : ∀ zs : List Bool, zs.length ≤ g.time n → (aux zs).length ≤ B := by
    intro zs h
    have := Nat.mul_le_mul_left (2*s) h
    simp only [aux,List.length_append,plen,marks_len,← Nat.mul_assoc]
    omega
  have out : ∀ (b : Bool) (zs : List Bool) (p : List Bits), zs.length < g.time n →
      p.length = 4 → (bank p).length ≤ 4*B →
      (cb b).OK i (home p (aux zs)) () i (home p (aux (b::zs))) [] (10000*(2*B+1)^2) := by
    intro b zs p h hp hb
    have hz := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hz
    have e : s*zs.length+s ≤ B := by rw [Nat.mul_assoc 2 s] at le;omega
    have v := many_ok (α:=α) i p (s*zs.length) s (8*B+4) r (by omega)
    rw [hp] at v
    simp only [aux,List.length_cons,Nat.mul_succ]
    apply v.weaken
    have e' := Nat.mul_le_mul (show s ≤ 2*B+1 by omega)
      (show 100*(8*B+4+1) ≤ 1000*(2*B+1) by omega)
    rw [Nat.mul_left_comm (2*B+1),← pow_two] at e'
    have hpos : 0 < (2*B+1)^2 := Nat.pow_pos (by omega)
    omega
  have h := execute_ok g.machine cb i (fun _ => []) aux n [] (marks (u n)) (g.time n) B
    size out (by simp;omega) (g.generates n ())
  simp only [aux,List.length_reverse,marks_len,List.length_nil,Nat.mul_zero] at h
  have flat (xs : Bits) : xs.flatMap (fun _ => ([] : List α)) = [] := by
    induction xs <;> simp [*]
  rw [flat] at h
  have q := prepare_ok (α:=α) g.machine [] ys (false::r) n B (by simp;omega)
  unfold findSize
  refine chain (add_ok i [] r false) (first (add_ok i [] (false::r) false) (first q h)) ?_
  simp only [countCost,cost,List.length_nil,List.length_cons,show bank [] = [] from rfl]
  omega

theorem countCost_poly {k B : ℕ → ℕ} (hk : Poly k) (hB : Poly B) :
    Poly (fun n => countCost n (k n) (B n)) := by
  unfold countCost prepCost execCost
  have e := hB.add (Poly.const 1)
  have t := (Poly.const 2).mul hB
  have v := (Poly.const 5).mul hB
  exact (((Poly.const 30).mul e).add
    ((Poly.size.mul ((Poly.const 1000).mul e)).add ((Poly.const 10000).mul e))).add
    (((hk.mul (stepCost_poly t)).add (Poly.const 1)).add
      ((v.mul ((Poly.const 50).mul (v.add (Poly.const 1)))).add (Poly.const 1)))

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
