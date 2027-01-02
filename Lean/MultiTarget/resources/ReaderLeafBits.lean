import ReaderFlatten
import PhysSuffix

/-! Reading a preassigned pattern in a growing record. The input
length, including all padding, is computed by an actual machine. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d a b : ℕ}
    {M N : ℕ → ℕ} {x : ∀ n, Bits (M n)} {y : ∀ n, Bits (N n)}

def bit (x : Bits a) (i : ℕ) : Bool := if h : i < a then x ⟨i,h⟩ else false

theorem bit_val (x : Bits a) (i : Fin a) : bit x i.val = x i := by
  rw [bit,dite_eq_left i.isLt]

theorem bit_min (x : Bits a) (i : ℕ) : bit x (min i a) = bit x i := by
  by_cases h : i ≤ a
  · rw [min_eq_left h]
  rw [min_eq_right (by omega),bit,bit,dite_eq_right (by omega),dite_eq_right (by omega)]

theorem bit_concat (x : Bits a) (y : Bits b) (i : ℕ) :
    bit (concat (x,y)) i = if i < a then bit x i else bit y (i-a) := by
  by_cases h : i < a
  · rw [ite_eq_left h,bit,bit,dite_eq_left h,dite_eq_left (show i < a+b by omega)]
    exact Physical.Suffix.low _ _ ⟨i,h⟩
  rw [ite_eq_right h,bit,bit]
  by_cases k : i < a+b
  · rw [dite_eq_left k,dite_eq_left (show i-a < b by omega)]
    convert Physical.Suffix.high x y ⟨i-a,by omega⟩ using 2
    exact Fin.ext (by simp;omega)
  rw [dite_eq_right k,dite_eq_right (show ¬i-a < b by omega)]

structure Pattern (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (x : ∀ n, Bits (M n)) where
  size : Counter input d (fun n _ _ => M n)
  cell : ∀ {f : ∀ n, X n → List ℕ → ℕ}, Counter input d f →
    Read input d (fun n z r => bit (x n) (f n z r))

namespace Pattern

def fixed (v : Bits a) : Pattern input d (fun _ => v) where
  size := Counter.const _
  cell i := ((Read.truncate a i).map (fun j => bit v j.val)).congr (by
    intro n z r _
    exact bit_min v _)

def clear (size : Counter input d (fun n _ _ => M n)) :
    Pattern input d (fun n => fun _ : Fin (M n) => false) where
  size := size
  cell _ := (Read.const false).congr (by intros; simp [bit])

def first (size : Counter input d (fun n _ _ => M n)) (v : Bool) :
    Pattern input d (fun n => fun i : Fin (M n+1) => if i = 0 then v else false) where
  size := size.add (Counter.const 1)
  cell i := ((Read.lt (Counter.const 0) i).map fun b => if b then false else v).congr (by
    intro n z r _
    simp only [decide_eq_true_eq,bit,Fin.ext_iff,Fin.val_zero]
    split_ifs <;> first | rfl | omega)

def join (u : Pattern input d x) (v : Pattern input d y) :
    Pattern input d (fun n => concat (x n,y n)) where
  size := u.size.add v.size
  cell i := ((Read.lt i u.size).chooseRead (u.cell i) (v.cell (i.sub u.size))).congr (by
    intros
    simp only [bit_concat,decide_eq_true_eq])

def xor {y : ∀ n, Bits (M n)} (u : Pattern input d x) (v : Pattern input d y) :
    Pattern input d (fun n i => x n i ^^ y n i) where
  size := u.size
  cell i := (((u.cell i).pair (v.cell i)).map fun t => t.1 ^^ t.2).congr (by
    intros
    unfold bit
    split <;> rfl)

end Pattern
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
