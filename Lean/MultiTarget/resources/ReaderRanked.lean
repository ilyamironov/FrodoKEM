import ReaderExprBatch
import ReaderRank
import ReaderWindow

/-! Random access for a layer indexed by the actual hardware enumeration.
The case proofs need only handle a valid rank. Every access outside the
array is handled once at the batch boundary. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {γ : Type} {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
  {k : ∀ n, X n → List ℕ → ℕ}
  {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Rank (A n)]
  [∀ n, Fintype (B n)] [∀ n, Rank (B n)]

def valueAt (T : Type) [Fintype T] [Rank T] [Nonempty T] (i : ℕ) : T :=
  if h : i < Fintype.card T then Rank.enum T ⟨i,h⟩ else Classical.arbitrary T

section
variable {T : Type} [Fintype T] [Rank T] [Nonempty T]

@[simp] theorem valueAt_pos (i : T) : valueAt T (Rank.position i) = i := by
  simp [valueAt,Rank.position]

def readValue (T : Type) [Fintype T] [Rank T] [Nonempty T] (i : Counter input d k) :
    Read input d (fun n x r => valueAt T (k n x r)) :=
  ((Read.truncate (Fintype.card T) i).map (fun j => valueAt T j.val)).congr (by
    intro n x r _
    simp only [cap]
    by_cases h : k n x r < Fintype.card T
    · rw [min_eq_left h.le]
    · simp [min_eq_right (Nat.le_of_not_gt h),valueAt,h])

end

theorem split_rank {T S : Type} [Fintype T] [Fintype S] [Rank T] [Rank S]
    (i : T) (j : S) :
    Rank.position (i,j) / Fintype.card S = Rank.position i ∧
    Rank.position (i,j) % Fintype.card S = Rank.position j := by
  have h := Rank.position_lt j
  rw [Rank.position_pair,Nat.add_mul_div_left _ _ (by omega : 0 < Fintype.card S),
    Nat.div_eq_of_lt h,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

namespace Formula
variable [Fintype γ] {zero : γ} {g : Gates γ}

def Scanned.branch {a b : ∀ n, X n → List ℕ → Plan γ} {t : ∀ n, X n → List ℕ → Bool}
    (test : Read input d t) (l : Scanned input d zero a) (r : Scanned input d zero b) :
    Scanned input d zero (fun n x ctx => if t n x ctx then a n x ctx else b n x ctx) :=
  Scanned.select test (arms:=fun u n x ctx => if u then a n x ctx else b n x ctx)
    (fun b => by cases b; exact r; exact l)

structure Item (input : ∀ n, X n → List Bool) (d : ℕ) (zero : γ) where
  val : ∀ n, X n → List ℕ → Plan γ
  scan : Scanned input d zero val

def Item.ofScan {v : ∀ n, X n → List ℕ → Plan γ} (s : Scanned input d zero v) :
    Item input d zero := ⟨_,s⟩

def Item.choose {t : ∀ n, X n → List ℕ → Bool} (c : Read input d t)
    (a b : Item input d zero) : Item input d zero :=
  .ofScan (.branch c a.scan b.scan)

def Item.bind {T : Type} [Fintype T] {v : ∀ n, X n → List ℕ → T} (c : Read input d v)
    (b : T → Item input d zero) : Item input d zero :=
  .ofScan (.select c (arms:=fun j => (b j).val) (fun j => (b j).scan))

def Item.leaf (g : Gates γ) (i : Counter input d k) : Item input d zero :=
  .ofScan (.leaf g i)

def Item.bit (g : Gates γ) {t : ∀ n, X n → List ℕ → Bool} (test : Read input d t) :
    Item input d zero := .ofScan (.bit g test)

def Item.lut (g : Gates γ) {t : ∀ n, X n → List ℕ → Table} (test : Read input d t)
    (a b c : Item input d zero) : Item input d zero :=
  .ofScan (.lut g test a.scan b.scan c.scan)

namespace Batch

variable {a : ∀ n, X n → List ℕ → Batch γ}

def ranged (size : Counter input d (fun n x r => (a n x r).count))
    (out : ∀ n x r t i, (a n x r).dest t i = t+i.val)
    (expr : ∀ {s : ∀ n, X n → List ℕ → ℕ}, Counter input (d+2) s → Item input (d+2) zero)
    (eq : ∀ {s : ∀ n, X n → List ℕ → ℕ} (src : Counter input (d+2) s) n x r,
      r.length = d+2 → ∀ i : Fin (a n x (r.drop 2)).count, atReg 1 r = i.val →
      (expr src).val n x r = (a n x (r.drop 2)).expr (s n x r) i) :
    Reader g input d zero a where
  count := size
  expr src := by
    let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
    refine (Scanned.branch (Read.lt j size.weaken.weaken) (expr src).scan
      (Scanned.bit g (Read.const false))).congr ?_
    intro n x r hr
    simp only [operand,decide_eq_true_eq]
    rw [show r.tail.tail = r.drop 2 by cases r with | nil => rfl | cons _ l => cases l <;> rfl]
    by_cases h : atReg 1 r < (a n x (r.drop 2)).count
    · rw [dite_eq_left h]
      exact (ite_eq_left h).trans (eq src n x r hr ⟨_,h⟩ rfl)
    · rw [dite_eq_right h]
      exact ite_eq_right h
  dest dst := by
    let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
    refine ((Read.lt j size.weaken.weaken).chooseCounter (dst.add j) (Counter.const 0)).congr ?_
    intro n x r _
    simp only [output,decide_eq_true_eq]
    rw [show r.tail.tail = r.drop 2 by cases r with | nil => rfl | cons _ l => cases l <;> rfl]
    by_cases h : atReg 1 r < (a n x (r.drop 2)).count
    · rw [dite_eq_left h,out]
      exact ite_eq_left h
    · rw [dite_eq_right h]
      exact ite_eq_right h

def unitReader (one : ∀ n x r, (a n x r).count = 1)
    (out : ∀ n x r t i, (a n x r).dest t i = t)
    (expr : ∀ {s : ∀ n, X n → List ℕ → ℕ}, Counter input (d+2) s →
      Scanned input (d+2) zero (fun n x r => operand g (a n x (r.drop 2)) (s n x r) 0)) :
    Reader g input d zero a :=
  ranged ((Counter.const 1).congr (by intros;rw [one])) (by
    intro n x r t i
    rw [out]
    have := one n x r
    omega) (fun src => Item.ofScan (expr src)) (by
      intro s src n x r _ i _
      have h := one n x (r.drop 2)
      have e : 0 = i.val := by omega
      exact (congrArg (operand g (a n x (r.drop 2)) (s n x r)) e).trans
        (operand_at g (a n x (r.drop 2)) (s n x r) i))

end Batch
end Formula
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
