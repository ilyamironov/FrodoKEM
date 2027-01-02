import MatRowPrinter
import Mathlib.Data.List.OfFn

/-! For each selected bit, print a conditional X and then advance the wire
cursor. Both zero and one bits take two printer steps. The input has a
fixed-length public prefix followed by a bank of bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Printer
open Simulation UniformCircuit
variable {α : Type} {n : ℕ}

variable (flip advance : α)

def scan : ℕ → List (Tick α)
  | 0 => []
  | k+1 => ⟨true,fun b => if b = some true then some flip else none⟩ ::
    write advance :: scan k

def tokens : List Bool → List α
  | [] => []
  | false :: bs => advance :: tokens bs
  | true :: bs => flip :: advance :: tokens bs

theorem scan_length (k : ℕ) : (scan flip advance k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih,mul_add]

theorem stream_scan (bs : List Bool) (k : ℕ) (h : k ≤ bs.length) :
    stream (scan flip advance k) bs = tokens flip advance (bs.take k) := by
  induction k generalizing bs with
  | zero => simp [scan,stream,tokens]
  | succ k ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have he := ih bs (by simpa using h)
      cases b <;> rw [scan,stream,stream] <;> simpa [tokens,write] using he

def copy (off k : ℕ) := List.replicate off skip ++ scan flip advance k

theorem copy_length (off k : ℕ) : (copy flip advance off k).length = off + 2*k := by
  rw [copy,List.length_append,List.length_replicate,scan_length]

def slice (bs : Fin n → Bool) (off k : ℕ) (h : off+k ≤ n) (i : Fin k) :=
  bs ⟨off+i.val,by omega⟩

theorem slice_eq (bs : Fin n → Bool) (off k : ℕ) (h : off+k ≤ n) :
    (((List.ofFn bs).drop off).take k) = List.ofFn (slice bs off k h) := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
    rfl

theorem copy_stream (pub : List Bool) (bs : Fin n → Bool) (off k : ℕ) (h : off+k ≤ n) :
    stream (copy flip advance (pub.length+off) k) (pub ++ List.ofFn bs) =
      tokens flip advance (List.ofFn (slice bs off k h)) := by
  rw [copy,skip_eq,← List.drop_drop,List.drop_left,stream_scan,slice_eq bs off k h]
  rw [List.length_drop,List.length_ofFn]
  omega

end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Printer
