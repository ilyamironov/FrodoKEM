import StreamPrint

/-! A script can read a fixed number of live unary registers. Its typing
index prevents out-of-bounds reads. Entering a loop binds two registers,
the number of iterations left after this one, then the zero-based index. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

open Box
variable {X : ℕ → Type} {input : ∀ n, X n → Bits}
    {word text : ∀ n, X n → List ℕ → List α} {d : ℕ}


def regs (ctx : List ℕ) := ctx.map marks
def store (ctx : List ℕ) (r : Bits) := bank (regs ctx) ++ r

@[simp] theorem store_cons (k : ℕ) (ctx : List ℕ) (r : Bits) :
    store (k::ctx) r = pack (marks k) ++ store ctx r := by simp [store,regs]
@[simp] theorem store_nil (r : Bits) : store [] r = r := rfl

structure Script (input : ∀ n, X n → Bits) (d : ℕ) (word : ∀ n, X n → List ℕ → List α) where
  program : Box α Unit
  time : ℕ → ℕ → ℕ
  poly : ∀ {R : ℕ → ℕ}, Poly R → Poly (fun n => time n (R n))
  correct : ∀ n x (ctx : List ℕ) (r : Bits) R, ctx.length = d → (store ctx r).length ≤ R →
    program.OK (Routine.home n (input n x)) (Box.home [] (store ctx r)) ()
      (Routine.home n (input n x)) (Box.home [] (store ctx r)) (word n x ctx) (time n R)

namespace Script

def printer (p : Script input 0 word) : Printer input (fun n x => word n x []) where
  program := p.program
  time := p.time
  poly := p.poly
  correct n x r R h := p.correct n x [] r R rfl h

def uniform [Fintype α] (p : Script input 0 word) :
    Uniform input (fun n x => word n x []) := p.printer.uniform

def lift {out : ∀ n, X n → List α} (p : Printer input out) :
    Script input d (fun n x _ => out n x) where
  program := p.program
  time := p.time
  poly := p.poly
  correct n x _ _ R _ h := p.correct n x _ R h

def append (p : Script input d word) (q : Script input d text) :
    Script input d (fun n x ctx => word n x ctx ++ text n x ctx) where
  program := p.program.bind fun _ => q.program
  time n r := p.time n r + q.time n r
  poly h := (p.poly h).add (q.poly h)
  correct n x ctx r R e h := seq (p.correct n x ctx r R e h) (q.correct n x ctx r R e h)

def congr (p : Script input d word)
    (h : ∀ n x ctx, ctx.length = d → word n x ctx = text n x ctx) : Script input d text :=
  { p with correct := fun n x ctx r R e b => by rw [← h _ _ _ e]; exact p.correct n x ctx r R e b }

def fixed : (l : List α) → Script input d (fun _ _ _ => l)
  | [] => ⟨done (), fun _ _ => 1,fun _ => Poly.const 1, fun _ _ _ _ _ _ _ => done_ok _ _ _⟩
  | b::l =>
    let t : Script input d (fun _ _ _ => [b]) :=
      ⟨write b, fun _ _ => 1,fun _ => Poly.const 1,fun _ _ _ _ _ _ _ => write_ok b _ _⟩
    t.append (fixed l)

def iterations (f : List ℕ → List α) (ctx : List ℕ) (i : ℕ) : ℕ → List α
  | 0 => []
  | k+1 => f (k::i::ctx) ++ iterations f ctx (i+1) k

def step (b : Box α Unit) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 0).bind fun u =>
    if u.isSome then b.bind fun _ => (Box.push 1 true).bind fun _ => done (.inl ())
    else (pull 0).bind fun _ => erase.bind fun _ => done (.inr ())

def loopCost (B t : ℕ) := 3000*(B+1)+t
def cleanup (B : ℕ) := 1000*(B+1)*(B+1)

theorem step_ok (p : Script input (d+2) word) (n : ℕ) (x : X n)
    (ctx : List ℕ) (r : Bits) (B i k : ℕ) (e : ctx.length = d)
    (h : (store (k::i::ctx) r).length ≤ B) :
    (loop (step p.program) ()).OK (Routine.home n (input n x)) (Box.home [] (store (k::i::ctx) r))
      () (Routine.home n (input n x)) (Box.home [] (store ctx r))
      (iterations (word n x) ctx i k) (k*loopCost B (p.time n B)+cleanup B) := by
  let a := Routine.home n (input n x)
  let z := store ctx r
  simp only [store_cons,List.length_append,plen,marks_len] at h
  induction k generalizing i with
  | zero =>
    rw [zero_mul,zero_add,iterations,store_cons,store_cons]
    apply stop
    unfold step
    refine chain (pop_ok a [] [] (pack (marks i) ++ z))
      (first (pull_ok a [] (pack (marks i) ++ z) false)
        (first (erase_ok a (marks i) z B (by simp [z];omega)) (done_ok _ _ _))) ?_
    have g := Nat.mul_le_mul_right (50*(B+1)) (show i+1 ≤ B+1 by omega)
    rw [Nat.mul_left_comm (B+1)] at g
    have b : B+1 ≤ (B+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
    simp only [cleanup,Box.cost,bound,List.length_append,List.length_nil,show bank [] = [] from rfl,
      plen,marks_len,z,Nat.mul_assoc]
    omega
  | succ k ih =>
    have hv := p.correct n x (k::i::ctx) r B (by simp [e])
      (by simp only [store_cons,List.length_append,plen,marks_len];omega)
    simp only [store_cons] at hv
    have hd := push_ok (α:=α) a [marks k] (marks i) z true
    have ee (q : Bits) : frame [marks k] q z = pair (marks k) q z := frame_snoc [] _ _ _
    rw [ee,ee] at hd
    rw [iterations,Nat.succ_mul,Nat.add_right_comm (k*loopCost B (p.time n B)),
      Nat.add_comm _ (loopCost B (p.time n B)),store_cons,store_cons]
    refine again (step p.program) (t:=()) ?_ (ih (i+1) (by omega))
    unfold step
    apply chain (pop_ok a [] (true::marks k) (pack (marks i) ++ z))
    · rw [← List.append_nil (word n x (k::i::ctx)),store_cons,store_cons]
      exact seq hv (first hd (done_ok _ _ _))
    · simp only [loopCost,bound,List.length_append,List.length_cons,List.length_nil,
        bank_cons,show bank [] = [] from rfl,plen,marks_len,z]
      omega

end Script
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
