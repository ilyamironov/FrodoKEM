import ReaderRadix

/-! Split a mixed-radix index on the machine tape. Zero denotes
absence and each present value uses its native rank plus one. In a
nested sum only the chosen constructor has present operands. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Radix
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7500

section
variable {α β : Type} (a : Radix α) (b : Radix β)

def number : Option α → ℕ
  | none => 0
  | some x => (a.read.symm x).val + 1

theorem number_lt (x : Option α) : a.number x ≤ a.size := by
  cases x with
  | none => exact Nat.zero_le _
  | some x => exact (a.read.symm x).isLt

def select [Fintype α] (i : ℕ) : Option α :=
  if h : i < Fintype.card α then some (a.index ⟨i,h⟩) else none

theorem select_number [Fintype α] (i : ℕ) :
    a.number (a.select i) = if i < Fintype.card α then i+1 else 0 := by
  unfold select
  split
  · simp [number,index]
  · rfl

theorem join_number (x : Option (Option α)) :
    a.number x.join = (optional a).number x - 1 := by
  rcases x with _|(_|x) <;> rfl

theorem left_number (x : Option (α ⊕ β)) :
    a.number (x.bind Sum.getLeft?) =
      (if a.size < (sum a b).number x then 0 else (sum a b).number x) := by
  rcases x with _|(x|x)
  · simp [number]
  · change _ = if a.size < (a.read.symm x).val+1 then 0 else (a.read.symm x).val+1
    rw [ite_eq_right (Nat.not_lt.mpr (a.read.symm x).isLt)]
    rfl
  · change _ = if a.size < a.size+(b.read.symm x).val+1 then 0 else _
    rw [ite_eq_left (by omega)]
    rfl

theorem right_number (x : Option (α ⊕ β)) :
    b.number (x.bind Sum.getRight?) = (sum a b).number x - a.size := by
  rcases x with _|(x|x)
  · simp [number]
  · exact (Nat.sub_eq_zero_of_le (a.read.symm x).isLt).symm
  · change (b.read.symm x).val + 1 = a.size+(b.read.symm x).val+1-a.size
    omega

def digits (x : Option (α × β)) :=
  pairDigits a.size b.size ((product a b).number x - 1)

theorem digits_some (x : α) (y : β) :
    digits a b (some (x,y)) = some (a.read.symm x,b.read.symm y) :=
  pairDigits_valid _ _

theorem product_first (x : Option (α × β)) :
    a.number (x.map Prod.fst) =
      if 0 < (product a b).number x then
        ((digits a b x).map (fun p => p.1.val)).getD 0 + 1 else 0 := by
  rcases x with _|⟨x,y⟩
  · simp [number]
  · rw [digits_some,ite_eq_left (show 0 < (product a b).number (some (x,y)) from Nat.succ_pos _)]
    rfl

theorem product_second (x : Option (α × β)) :
    b.number (x.map Prod.snd) =
      if 0 < (product a b).number x then
        ((digits a b x).map (fun p => p.2.val)).getD 0 + 1 else 0 := by
  rcases x with _|⟨x,y⟩
  · simp [number]
  · rw [digits_some,ite_eq_left (show 0 < (product a b).number (some (x,y)) from Nat.succ_pos _)]
    rfl

end

variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {A B : ℕ → Type} {a : ∀ n, Radix (A n)} {b : ∀ n, Radix (B n)}

structure Digit (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (a : ∀ n, Radix (A n)) (v : ∀ n, X n → List ℕ → Option (A n)) where
  counter : Counter input d (fun n x r => (a n).number (v n x r))

namespace Digit

def start [∀ n, Fintype (A n)] (a : ∀ n, Radix (A n)) {f : ∀ n, X n → List ℕ → ℕ}
    (index : Counter input d f) (count : Counter input d (fun n _ _ => Fintype.card (A n))) :
    Digit input d a (fun n x r => (a n).select (f n x r)) :=
  ⟨((Read.lt index count).chooseCounter (index.add (Counter.const 1)) (Counter.const 0)).congr (by
    intro n x r _
    simp only [select_number,decide_eq_true_eq])⟩

def join {v : ∀ n, X n → List ℕ → Option (Option (A n))}
    (z : Digit input d (fun n => optional (a n)) v) :
    Digit input d a (fun n x r => (v n x r).join) :=
  ⟨(z.counter.sub (Counter.const 1)).congr fun _ _ _ _ => (join_number _ _).symm⟩

def untransport (e : ∀ n, A n ≃ B n) {v : ∀ n, X n → List ℕ → Option (B n)}
    (z : Digit input d (fun n => transport (a n) (e n)) v) :
    Digit input d a (fun n x r => (v n x r).map (e n).symm) :=
  ⟨z.counter.congr (by intro n x r _; cases v n x r <;> rfl)⟩

section
variable {v : ∀ n, X n → List ℕ → Option (A n ⊕ B n)}
    (z : Digit input d (fun n => sum (a n) (b n)) v)
    (width : Counter input d (fun n _ _ => (a n).size))

def left : Digit input d a (fun n x r => (v n x r).bind Sum.getLeft?) :=
  ⟨((Read.lt width z.counter).chooseCounter (Counter.const 0) z.counter).congr (by
    intro n x r _
    simp only [decide_eq_true_eq]
    exact (left_number (a n) (b n) (v n x r)).symm)⟩

def right : Digit input d b (fun n x r => (v n x r).bind Sum.getRight?) :=
  ⟨(z.counter.sub width).congr fun _ _ _ _ => (right_number _ _ _).symm⟩
end

section
variable {v : ∀ n, X n → List ℕ → Option (A n × B n)}
    (z : Digit input d (fun n => product (a n) (b n)) v)
    (m : Counter input d (fun n _ _ => (a n).size))
    (k : Counter input d (fun n _ _ => (b n).size))

def first : Digit input d a (fun n x r => (v n x r).map Prod.fst) :=
  let pair := (z.counter.sub (Counter.const 1)).splitPair m k
  ⟨((Read.lt (Counter.const 0) z.counter).chooseCounter
    (pair.first.add (Counter.const 1)) (Counter.const 0)).congr (by
      intro n x r _
      simp only [decide_eq_true_eq]
      exact (product_first (a n) (b n) (v n x r)).symm)⟩

def second : Digit input d b (fun n x r => (v n x r).map Prod.snd) :=
  let pair := (z.counter.sub (Counter.const 1)).splitPair m k
  ⟨((Read.lt (Counter.const 0) z.counter).chooseCounter
    (pair.second.add (Counter.const 1)) (Counter.const 0)).congr (by
      intro n x r _
      simp only [decide_eq_true_eq]
      exact (product_second (a n) (b n) (v n x r)).symm)⟩
end

end Digit
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Radix
