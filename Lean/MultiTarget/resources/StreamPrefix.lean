import StreamCopy
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def copyPrefix (m : Machine Bool) (s : ℕ) : Box α Unit :=
  (add 0 false).bind fun _ =>
  (add 0 false).bind fun _ =>
  (findSize m s).bind fun _ =>
  (loop delimiterStep ()).bind fun _ =>
  (loop consumeStep ()).bind fun _ =>
  recover.bind fun _ =>
  loop convertStep ()

def prefixCost (n k B : ℕ) :=
  countCost n k B + (B+1)*(5000*(B+1))

theorem copyPrefix_ok {u : ℕ → ℕ} (g : Unary u) (s n B : ℕ) (xs ys r : Bits)
    (len : xs.length = s*u n)
    (le : n+r.length+2*g.time n+2*s*g.time n+s+7 ≤ B)
    (en : n+xs.length+r.length+3 ≤ B) :
    (copyPrefix g.machine s (α:=α)).OK (Routine.home n (xs ++ ys)) (home [] r) ()
      (Routine.home n (xs ++ ys)) (primed xs r) [] (prefixCost n (g.time n) B) := by
  let i := Routine.home n (xs ++ ys)
  let l := false::marks n
  have h := findSize_ok (α:=α) g s n B (xs ++ ys) (false::false::r) (by simp;omega)
  rw [← len] at h
  have a := delimiter_ok (α:=α) [] (xs ++ ys) n (pair (marks xs.length) [] (false::r))
  rw [List.append_nil] at a
  have b := consume_ok (α:=α) l xs ys [] (false::r) B (by simp;omega)
  rw [List.append_nil] at b
  have c := recover_ok (α:=α) (xs.reverse ++ l) ys (pair xs.reverse [] r)
  have eq : (xs.reverse ++ l).reverse ++ ys = marks n ++ false::(xs ++ ys) := by
    simp [l,marks]
  rw [eq] at c
  have d := convert_ok (α:=α) i xs.reverse [] r B (by simp;omega)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at d
  unfold copyPrefix
  refine chain (add_ok i [] r false) (first (add_ok i [] (false::r) false)
    (first h (first a (first b (first c d))))) ?_
  simp only [prefixCost,cost,l,show bank [] = [] from rfl,List.length_nil,List.length_cons,
    List.length_append,List.length_reverse,marks_len]
  have e := Nat.mul_le_mul_right (1000*(B+1)) (show xs.length+1 ≤ B+1 by omega)
  have f := Nat.mul_le_mul_right (3000*(B+1)) (show xs.length+1 ≤ B+1 by omega)
  rw [Nat.mul_left_comm (B+1) 5000]
  rw [Nat.mul_left_comm (B+1) 1000] at e
  rw [Nat.mul_left_comm (B+1) 3000] at f
  have v : B+1 ≤ (B+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem prefixCost_poly {k B : ℕ → ℕ} (hk : Poly k) (hB : Poly B) :
    Poly (fun n => prefixCost n (k n) (B n)) := by
  have e := hB.add (Poly.const 1)
  exact (countCost_poly hk hB).add (e.mul ((Poly.const 5000).mul e))

def write (b : α) : Box α Unit := one fun _ w => ⟨(),.stay,.stay,w,some b⟩

theorem write_ok (b : α) (i w : Tape) : (write b).OK i w () i w [b] 1 :=
  single _ _ _ ⟨(),.stay,.stay,w.head,some b⟩ rfl

def copyRun [Fintype β] (users : Machine Bool) (s : ℕ) (m : Machine β)
    (cb : β → Box α Unit) : Box α Unit :=
  (copyPrefix users s).bind fun _ =>
  prepare.bind fun h => execute m cb h

def copyCost (n k t B : ℕ) := prefixCost n k B + (prepCost n B + execCost t B)

theorem copyCost_poly {k t B : ℕ → ℕ} (hk : Poly k) (ht : Poly t) (hB : Poly B) :
    Poly (fun n => copyCost n (k n) (t n) (B n)) := by
  have e := hB.add (Poly.const 1)
  have w := (Poly.const 2).mul hB
  have v := (Poly.const 5).mul hB
  exact (prefixCost_poly hk hB).add
    (((Poly.size.mul ((Poly.const 1000).mul e)).add ((Poly.const 10000).mul e)).add
    (((ht.mul (stepCost_poly w)).add (Poly.const 1)).add
      ((v.mul ((Poly.const 50).mul (v.add (Poly.const 1)))).add (Poly.const 1))))

theorem copyRun_ok [Fintype β] {u : ℕ → ℕ} (g : Unary u) (s : ℕ) (m : Machine β)
    (cb : β → Box α Unit) (f : β → List α) (aux : List β → Bits)
    (n : ℕ) (xs ys : Bits) (zs : List β) (k B : ℕ)
    (len : xs.length = s*u n)
    (le : n+(aux []).length+2*g.time n+2*s*g.time n+s+7 ≤ B)
    (en : n+xs.length+(aux []).length+3+2*k ≤ B)
    (size : ∀ zs, zs.length ≤ k → (aux zs).length ≤ B)
    (out : ∀ (b : β) (zs : List β) (p : List Bits), zs.length < k →
      p.length = 4 → (bank p).length ≤ 4*B →
      (cb b).OK (Routine.home n (xs ++ ys)) (home p (aux zs)) ()
        (Routine.home n (xs ++ ys)) (home p (aux (b::zs))) (f b) (10000*(2*B+1)^2))
    (halt : m.emits n xs k zs) :
    (copyRun g.machine s m cb).OK (Routine.home n (xs ++ ys)) (home [] (aux [])) ()
      (Routine.home n (xs ++ ys)) (home [] (aux zs.reverse)) (zs.flatMap f)
      (copyCost n (g.time n) k B) := by
  have e := execute_ok m cb (Routine.home n (xs ++ ys)) f aux n xs zs k B size out (by omega) halt
  unfold copyRun copyCost
  exact first (copyPrefix_ok g s n B xs ys (aux []) len le (by omega))
    (first (prepare_ok m xs (xs ++ ys) (aux []) n B (by omega)) e)

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
