import SynthReaderMachine
import ReaderSequence
import Mathlib.Logic.Equiv.Fin.Basic

/-! Gate-level addressing with four separate certified projections.
Each instruction has three unbounded wire coordinates, a small opcode
and a binary literal. Only the opcode ranges over the finite control.
The two potentially large header literals remain bit strings. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

namespace Directory
variable {γ : Type} [Fintype γ] {m t g : ℕ}

def numeral (tape : List Bool) (g i : ℕ) :=
  (List.ofFn fun j : Fin g => (tape[i * (g + g) + j.val]?).getD false |>.toNat).sum

private theorem sum_initial (k : ℕ) (h : k ≤ g) :
    (List.ofFn fun j : Fin g => if j.val < k then 1 else 0).sum = k := by
  induction g generalizing k with
  | zero => simp; omega
  | succ g ih =>
    rw [List.ofFn_succ, List.sum_cons]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Fin.val_zero,Fin.val_succ,Nat.succ_lt_succ_iff,Nat.zero_lt_succ,ite_true]
      rw [ih k (by omega), Nat.add_comm]

theorem numeral_image {f : Fin m → List Bool} (h : ∀ i, (f i).length ≤ g) (i : Fin m) :
    numeral (image g f) g i.val = (f i).length := by
  unfold numeral
  refine Eq.trans ?_ (sum_initial _ (h i))
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext j
  rw [bit_at h i (by omega),record,
    List.getElem?_append_left (by rw [mask_length (h i)]; exact j.isLt),mask]
  by_cases e : j.val < (f i).length
  · rw [List.getElem?_append_left (by simpa using e),List.getElem?_replicate_of_lt e,ite_eq_left e]
    rfl
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),List.length_replicate,
      List.getElem?_replicate_of_lt (by omega),ite_eq_right e]
    rfl

def number {d : ℕ} {a b : ∀ _ : ℕ, List Bool → List ℕ → ℕ}
    (width : Counter raw d a) (idx : Counter raw d b) :
    Counter raw d (fun n x r => numeral x (a n x r) (b n x r)) :=
  let offset := (idx.mul (width.add width)).weaken.weaken
  let test := Read.bit (offset.add (Counter.reg ⟨1,by omega⟩))
  width.sum (test.counter (fun o => (o.getD false).toNat))

def base (t i : ℕ) := (5*t+1)*i
def loc (t i j r : ℕ) := 5*j+r+1+base t i

def decode (zero : γ) (k : ℕ) :=
  if h : k < Fintype.card γ then (Fintype.equivFin γ).symm ⟨k,h⟩ else zero

def field (x : List Bool) (g t i j r : ℕ) := numeral x g (loc t i j r)

def line (zero : γ) (x : List Bool) (g t i j : ℕ) : Instruction γ :=
  let a := field x g t i j
  (a 0,a 1,a 2,decode zero (a 3))

def listing (zero : γ) (x : List Bool) (g t i : ℕ) :=
  List.ofFn fun j : Fin (numeral x g (base t i)) => line zero x g t i j.val

def count : Counter raw 3 (fun _ x r => numeral x (atReg 2 r) (base (atReg 1 r) (atReg 0 r))) :=
  number (Counter.reg (d := 3) 2)
    ((((Counter.const 5).mul (Counter.reg 1)).add (Counter.const 1)).mul (Counter.reg 0))

def position (k : ℕ) : Counter raw 4 (fun _ _ r =>
    loc (atReg 1 r.tail) (atReg 0 r.tail) (atReg 0 r) k) :=
  let b := ((((Counter.const (d := 3) (input := raw) 5).mul (Counter.reg 1)).add
    (Counter.const 1)).mul (Counter.reg 0)).weaken
  ((((Counter.const 5).mul (Counter.reg 0)).add (Counter.const k)).add (Counter.const 1)).add b

def get (k : ℕ) : Counter raw 4 (fun _ x r =>
    field x (atReg 2 r.tail) (atReg 1 r.tail) (atReg 0 r.tail) (atReg 0 r) k) :=
  number (Counter.reg (d := 3) 2).weaken (position k)

def code (zero : γ) : Read raw 4 (fun _ x r => decode zero
    (field x (atReg 2 r.tail) (atReg 1 r.tail) (atReg 0 r.tail) (atReg 0 r) 3)) :=
  ((Read.truncate (Fintype.card γ) (get 3)).map (fun i => decode zero i.val)).congr (by
    intro n x r _
    let k := field x (atReg 2 r.tail) (atReg 1 r.tail) (atReg 0 r.tail) (atReg 0 r) 3
    change decode zero (min k (Fintype.card γ)) = decode zero k
    by_cases h : k < Fintype.card γ
    · rw [min_eq_left h.le]
    · simp [decode,min_eq_right (Nat.le_of_not_lt h),h])

def project (zero : γ) (part : Part γ) : Counter raw 4 (fun _ x r =>
    part.project (line zero x (atReg 2 r.tail) (atReg 1 r.tail) (atReg 0 r.tail) (atReg 0 r))) := by
  cases part with
  | a => exact get 0
  | b => exact get 1
  | c => exact get 2
  | tag f => exact (code zero).counter f

def indexed (zero : γ) : Indexed raw 3 zero (fun _ x r =>
    listing zero x (atReg 2 r) (atReg 1 r) (atReg 0 r)) where
  proj part := {
    count := count.congr (by intros; rw [List.length_map,listing,List.length_ofFn])
    cell := ((Read.lt (Counter.reg 0) count.weaken).chooseCounter
      (project zero part) (Counter.const (part.project (0,0,0,zero)))).congr (by
        intro n x r _
        simp only [listing,List.getElem?_map,List.getElem?_ofFn]
        by_cases h : atReg 0 r < numeral x (atReg 2 r.tail) (base (atReg 1 r.tail) (atReg 0 r.tail)) <;>
          simp [h]) }

end Directory

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
