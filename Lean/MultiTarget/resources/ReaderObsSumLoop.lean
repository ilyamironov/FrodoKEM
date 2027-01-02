import ReaderObsArithmeticStack
import StreamOfFn

/-! A sum over a live interval. The accumulated value is parked below
all registers so that the body sees exactly the registers of a
`Script.forCounter` loop. A bound on *values* is obtained by running
the correctness theorem without the extra register. This avoids
iterating a polynomial once per loop iteration. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
variable {α : Type} {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {g : ∀ n, X n → List ℕ → ℕ}

namespace Counter

def terms (f : List ℕ → ℕ) (ctx : List ℕ) (i k : ℕ) :=
  List.ofFn (fun j : Fin k => f ((k-1-j.val)::(i+j.val)::ctx))

theorem terms_succ (f : List ℕ → ℕ) (ctx : List ℕ) (i k : ℕ) :
    terms f ctx i (k+1) = f (k::i::ctx) :: terms f ctx (i+1) k := by
  unfold terms
  rw [List.ofFn_succ]
  simp only [Fin.val_zero,Nat.add_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.val_succ]
  congr 2
  funext j
  rw [show k-(j.val+1) = k-1-j.val by omega,show i+(j.val+1) = i+1+j.val by omega]

def sumSize (d B L : ℕ) := B+d+2+2*L+1

def sumOverhead (M : ℕ) := regCost M + (M+1)*regCost M

def sumStep (d : ℕ) (body : Box α Unit) (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pop 0).bind fun u =>
    if u.isSome then
      body.bind fun _ =>
      (loop (slideStep (d+2)) ()).bind fun _ =>
      (Box.push 1 true).bind fun _ => done (.inl ())
    else
      (pull 0).bind fun _ =>
      erase.bind fun _ =>
      (Box.add 0 false).bind fun _ =>
      (loop (drainStep false d) ()).bind fun _ => done (.inr ())

theorem sumStop (a : Tape) (body : Box α Unit) (ctx : List ℕ)
    (r : Bits) (i z M : ℕ)
    (h : (store (0::i::ctx) (pack (marks z) ++ r)).length + ctx.length ≤ M) :
    (sumStep ctx.length body ()).OK a (Box.home [] (store (0::i::ctx) (pack (marks z) ++ r)))
      (.inr ()) a (frame [] (marks z) (store ctx r)) [] (3*sumOverhead M) := by
  let t := store ctx (pack (marks z) ++ r)
  have len : (regs ctx).length = ctx.length := by simp [regs]
  have h' : 2*i+2+t.length+ctx.length ≤ M := by
    simp only [store_cons,List.length_append,plen,marks_len] at h
    unfold t
    omega
  have ht : t.length = (bank (regs ctx)).length + (2*z+1+r.length) := by
    simp only [t,store,List.length_append,plen,marks_len]
  have q := drain_ok (α:=α) false a (regs ctx) r 0 z M (by omega)
  rw [len,show combine false 0 z = z by simp [combine]] at q
  rw [store_cons,store_cons]
  unfold sumStep
  refine chain (pop_ok a [] [] (pack (marks i) ++ t))
    (first (pull_ok a [] (pack (marks i) ++ t) false)
      (first (erase_ok a (marks i) t M (by simp only [plen,marks_len];omega))
        (first (add_ok a [] t false) (first q (done_ok _ _ _))))) ?_
  have v := Nat.mul_le_mul_right (regCost M) (show z+1 ≤ M+1 by omega)
  have u := Nat.mul_le_mul (show i+1 ≤ M+1 by omega)
    (show 50*(M+1) ≤ regCost M by unfold regCost;omega)
  simp only [sumOverhead,Box.cost,bound,show bank [] = [] from rfl,List.length_nil,
      List.length_append,plen,marks_len]
  unfold regCost at u v ⊢
  omega

theorem sumLoop (b : Counter input (d+2) g) (n : ℕ) (x : X n)
    (ctx : List ℕ) (r : Bits) (B L i k z : ℕ) (e : ctx.length = d)
    (h : (store (k::i::ctx) r).length ≤ B) (hL : z + k * b.time n B ≤ L) :
    let M := sumSize d B L
    z + (terms (g n x) ctx i k).sum ≤ L ∧
    (loop (sumStep d (b.program (α:=α))) ()).OK (Routine.home n (input n x))
      (Box.home [] (store (k::i::ctx) (pack (marks z) ++ r))) ()
      (Routine.home n (input n x))
      (frame [] (marks (z + (terms (g n x) ctx i k).sum)) (store ctx r)) []
      ((k+1) * (3*sumOverhead M + b.time n M)) := by
  let M := sumSize d B L
  let a := Routine.home n (input n x)
  simp only [store_cons,List.length_append,plen,marks_len] at h
  induction k generalizing i z with
  | zero =>
    simp only [terms,List.ofFn_zero,List.sum_nil,Nat.add_zero,zero_add,one_mul]
    have stop₀ := sumStop a (b.program (α:=α)) ctx r i z M (by
      simp only [store_cons]
      simp only [List.length_append,plen,marks_len,store,M,sumSize]
      simp only [store,List.length_append] at h
      omega)
    rw [e] at stop₀
    exact ⟨by omega,stop _ (stop₀.weaken (Nat.le_add_right _ _))⟩
  | succ k ih =>
    let c := k::i::ctx
    let v := g n x c
    let t := pack (marks z) ++ r
    have ec : c.length = d+2 := by simp [c,e]
    have hb : (store c r).length ≤ B := by
      simp only [c,store_cons,List.length_append,plen,marks_len]
      omega
    have hv : v ≤ b.time n B := (b.correct (α:=α) n x c r B ec hb).1
    rw [Nat.succ_mul] at hL
    obtain ⟨le,more⟩ := ih (i+1) (z+v) (by omega) (by omega)
    rw [terms_succ,List.sum_cons,← Nat.add_assoc]
    refine ⟨le,?_⟩
    have hm : (store c t).length ≤ M := by
      simp only [store,List.length_append,M,sumSize,t,plen,marks_len] at hb ⊢
      omega
    have body := (b.correct (α:=α) n x c t M ec hm).2
    have storeEq (u : Bits) : Box.home (regs c) u = Box.home [] (store c u) := rfl
    have slide := slideStep_ok (α:=α) a (regs c) r z v M (by
      simp only [store,List.length_append] at hb
      rw [show (regs c).length = d+2 by simp [regs,ec]]
      unfold M sumSize
      omega)
    rw [show (regs c).length = d+2 by simp [regs,ec],storeEq] at slide
    let w := store ctx (pack (marks (z+v)) ++ r)
    have pushOne := push_ok (α:=α) a [marks k] (marks i) w true
    have ee (q : Bits) : frame [marks k] q w = pair (marks k) q w := frame_snoc [] _ _ _
    rw [ee,ee] at pushOne
    rw [Nat.succ_mul,Nat.add_comm _ (3*sumOverhead _ + _),store_cons,store_cons]
    refine again (sumStep d b.program) (xs:=[]) (t:=()) ?_ more
    unfold sumStep
    rw [show duo (regs c) r v z = frame [] (marks v) (store c t) from rfl] at slide
    unfold c at slide
    simp only [store_cons] at slide ⊢
    unfold c at body
    simp only [store_cons] at body
    refine chain (pop_ok a [] (true::marks k) (pack (marks i) ++ store ctx t))
      (first body (first slide (first pushOne (done_ok _ _ _)))) ?_
    have u := Nat.mul_le_mul_right (regCost M) (show v+1 ≤ M+1 by unfold M sumSize;omega)
    simp only [sumOverhead,bound,bank_cons,show bank [] = [] from rfl,List.length_nil,
        List.length_cons,List.length_append,plen,marks_len,w,t,store] at h ⊢
    unfold regCost at u ⊢
    unfold M sumSize at u ⊢
    omega

end Counter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
