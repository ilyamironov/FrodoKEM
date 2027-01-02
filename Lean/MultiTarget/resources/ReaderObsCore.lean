import StreamAccess

/-! Finite observations compose with bounded control, including when a
branch constructs a new unary counter. Saturating a counter returns a
finite value while removing the entire register even on overflow. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {α γ δ : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f : ∀ n, X n → List ℕ → γ} {val : ∀ n, X n → List ℕ → ℕ}

def Read.const (v : γ) : Read input d (fun _ _ _ => v) where
  program := done v
  time _ _ := 1
  poly _ := Poly.const 1
  correct _ _ _ _ _ _ _ := done_ok _ _ _

def Read.congr {g : ∀ n, X n → List ℕ → γ} (a : Read input d f)
    (h : ∀ n x ctx, ctx.length = d → f n x ctx = g n x ctx) : Read input d g :=
  { a with correct := fun n x ctx r R e b => by rw [← h _ _ _ e]; exact a.correct n x ctx r R e b }

def Counter.congr {g : ∀ n, X n → List ℕ → ℕ} (a : Counter input d val)
    (h : ∀ n x ctx, ctx.length = d → val n x ctx = g n x ctx) : Counter input d g :=
  { a with correct := fun n x ctx r R e b => by rw [← h _ _ _ e]; exact a.correct n x ctx r R e b }

namespace Read
variable [Fintype γ] (a : Read input d f)

def map (g : γ → δ) : Read input d (fun n x ctx => g (f n x ctx)) where
  program := a.program.bind fun b => done (g b)
  time n R := a.time n R + 1
  poly h := (a.poly h).add (Poly.const 1)
  correct n x ctx r R e b := first (a.correct n x ctx r R e b) (done_ok _ _ _)

def pair [Fintype δ] {g : ∀ n, X n → List ℕ → δ} (b : Read input d g) :
    Read input d (fun n x ctx => (f n x ctx,g n x ctx)) where
  program := a.program.bind fun y => b.program.bind fun z => done (y,z)
  time n R := a.time n R + (b.time n R + 1)
  poly h := (a.poly h).add ((b.poly h).add (Poly.const 1))
  correct n x ctx r R e h :=
    first (a.correct n x ctx r R e h) (first (b.correct n x ctx r R e h) (done_ok _ _ _))

def branchRead {body : γ → ∀ n, X n → List ℕ → δ} (p : ∀ b, Read input d (body b)) :
    Read input d (fun n x ctx => body (f n x ctx) n x ctx) where
  program := a.program.bind fun b => (p b).program
  time n R := a.time n R + Finset.univ.sup (fun b : γ => (p b).time n R)
  poly h := (a.poly h).add (finite_max_cost _ _ (fun b => (p b).poly h))
  correct n x ctx r R e h := by
    apply first (a.correct n x ctx r R e h)
    apply ((p (f n x ctx)).correct n x ctx r R e h).weaken
    exact Finset.le_sup (f:=fun b : γ => (p b).time n R) (Finset.mem_univ _)

def branchCounter {body : γ → ∀ n, X n → List ℕ → ℕ} (p : ∀ b, Counter input d (body b)) :
    Counter input d (fun n x ctx => body (f n x ctx) n x ctx) where
  program := a.program.bind fun b => (p b).program
  time n R := a.time n R + Finset.univ.sup (fun b : γ => (p b).time n R)
  poly h := (a.poly h).add (finite_max_cost _ _ (fun b => (p b).poly h))
  correct := by
    intro α n x ctx r R e h
    obtain ⟨le,pr⟩ := (p (f n x ctx)).correct (α:=α) n x ctx r R e h
    have lt : (p (f n x ctx)).time n R ≤ Finset.univ.sup (fun b : γ => (p b).time n R) :=
      Finset.le_sup (f:=fun b : γ => (p b).time n R) (Finset.mem_univ _)
    exact ⟨(le.trans lt).trans (Nat.le_add_left _ _), first (a.correct n x ctx r R e h) (pr.weaken lt)⟩

def counter (g : γ → ℕ) : Counter input d (fun n x ctx => g (f n x ctx)) :=
  a.branchCounter (body:=fun b _ _ _ => g b) (fun b => Counter.const (g b))

end Read

def cap (k v : ℕ) : Fin (k+1) := ⟨min v k,by omega⟩

namespace Box

def cappedRead : (k : ℕ) → Box α (Fin (k+1))
  | 0 => erase.bind fun _ => done 0
  | k+1 => (pop 0).bind fun u =>
    if u.isSome then (cappedRead k).bind fun x => done x.succ
    else (pull 0).bind fun _ => done 0

def cappedReadCost (k B : ℕ) := (B+1)*(50*(B+1))+1+k*rankCost B

theorem cappedRead_ok (i : Tape) (k n B : ℕ) (r : Bits) (le : 2*n+1+r.length ≤ B) :
    (cappedRead k (α:=α)).OK i (frame [] (marks n) r) (cap k n)
      i (home [] r) [] (cappedReadCost k B) := by
  induction k generalizing n with
  | zero =>
    rw [cappedRead,show cap 0 n = 0 by apply Fin.ext; simp [cap]]
    refine chain (erase_ok i (marks n) r B (by simp;omega)) (done_ok _ _ _) ?_
    simp only [cappedReadCost,zero_mul,Nat.add_zero,marks_len]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  | succ k ih =>
    rw [cappedRead,cappedReadCost,Nat.succ_mul k,← Nat.add_assoc,← cappedReadCost]
    cases n with
    | zero =>
      rw [show cap (k+1) 0 = 0 by rfl]
      refine chain (pop_ok i [] [] r) (first (pull_ok i [] r false) (done_ok _ _ _)) ?_
      simp only [bound,cost,show bank [] = [] from rfl,List.length_nil,rankCost]
      omega
    | succ n =>
      have eq : cap (k+1) (n+1) = (cap k n).succ := by
        apply Fin.ext
        simp only [cap,Fin.val_succ]
        omega
      rw [eq]
      refine chain (pop_ok i [] (true::marks n) r)
        (first (ih n (by omega)) (done_ok _ _ _)) ?_
      simp only [bound,show bank [] = [] from rfl,List.length_nil,List.length_cons,marks_len,rankCost]
      omega

end Box

def Read.truncate (k : ℕ) (a : Counter input d val) :
    Read input d (fun n x ctx => cap k (val n x ctx)) where
  program := a.program.bind fun _ => cappedRead k
  time n R := a.time n R + cappedReadCost k (2*a.time n R+1+R)
  poly h := by
    have t := a.poly h
    have b := ((((Poly.const 2).mul t).add (Poly.const 1)).add h).add (Poly.const 1)
    exact t.add (((b.mul ((Poly.const 50).mul b)).add (Poly.const 1)).add
      ((Poly.const k).mul ((Poly.const 1000).mul b)))
  correct := by
    intro α n x ctx r R e h
    obtain ⟨le,pr⟩ := a.correct (α:=α) n x ctx r R e h
    exact first pr (cappedRead_ok _ k _ _ _ (by omega))

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
