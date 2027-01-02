import RoutePrintClock
import RoutePrintScan
import StructTape

/-! Building blocks for varying widths. A position is a varying Fin index
with a loop that emits its unary offset. All original assembler gates,
including header literals and both oracle ports, use the same encoding.
Packet scans can dispatch arbitrary static gate lists on a bounded
subregister of a growing register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w f : ℕ → ℕ}
open Assembler (instruction ins literal)
open Routine.Gen (copies)


structure Position (w : ℕ → ℕ) where
  wire : ∀ n, Fin (w n + 1)
  loops : Repeater (fun n => (wire n).val)

namespace Position

def zero : Position w := ⟨fun _ => 0, Repeater.const 0⟩
def last (v : Repeater w) : Position w := ⟨fun n => Fin.last (w n),v⟩
def atMost (v : Repeater f) (h : ∀ n, f n ≤ w n) : Position w :=
  ⟨fun n => ⟨f n,Nat.lt_succ_of_le (h n)⟩,v⟩

variable (i j k : Position w)

def offset (t : Token p) : Gen (fun n _ => List.replicate (i.wire n).val t) :=
  (i.loops.build (Gen.fixed [t])).congr fun _ _ => copies_single _ _

def move (p : Profile) :
    Gen (fun n _ => Assembler.move (p:=p) (i.wire n) (j.wire n) (k.wire n)) :=
  (Gen.fixed [literal .reset]).append
    (((i.offset (literal .incA)).append (j.offset (literal .incB))).append (k.offset (literal .incC)))

def issue (t : Token p) :
    Gen (fun n _ => Assembler.issue (i.wire n) (j.wire n) (k.wire n) t) :=
  (move i j k p).append (Gen.fixed [t,literal .reset])

end Position

inductive Gate (p : Profile) (w : ℕ → ℕ)
  | x (i : Position w)
  | cx (i j : Position w)
  | ccx (i j k : Position w)
  | had (i : Position w)
  | t (i : Position w)
  | tdg (i : Position w)
  | read (x : Header p) (i : Position w)
  | swap (x y : Header p) (i : Position w)
  | shared
  | privateHash

namespace Gate
def op (n : ℕ) : Gate p w → Op p (w n+1)
  | .x i => .localGate (.x (i.wire n))
  | .cx i j => .localGate (.cx (i.wire n) (j.wire n))
  | .ccx i j k => .localGate (.ccx (i.wire n) (j.wire n) (k.wire n))
  | .had i => .localGate (.had (i.wire n))
  | .t i => .localGate (.t (i.wire n))
  | .tdg i => .localGate (.tdg (i.wire n))
  | .read hx i => .localGate (.read hx (i.wire n))
  | .swap hx y i => .localGate (.swap hx y (i.wire n))
  | .shared => .shared
  | .privateHash => .privateHash

def generate : (g : Gate p w) → Gen (fun n _ => instruction (g.op n))
  | .x i => i.issue .zero .zero (literal .flip)
  | .cx i j => i.issue j .zero (literal .cx)
  | .ccx i j k => i.issue j k (literal .ccx)
  | .had i => i.issue .zero .zero (literal .had)
  | .t i => i.issue .zero .zero (literal .t)
  | .tdg i => i.issue .zero .zero (literal .tdg)
  | .read hx i => i.issue .zero .zero (.read,hx,(initial p 0).1)
  | .swap hx y i => i.issue .zero .zero (.swap,hx,y)
  | .shared => Gen.fixed [literal .expand,literal .reset]
  | .privateHash => Gen.fixed [literal .hash,literal .reset]
end Gate

theorem flatMap_copies {A B : Type} (f : A → List B) (k : ℕ) (l : List A) :
    (copies k l).flatMap f = copies k (l.flatMap f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_add,copies_add,List.flatMap_append,ih]
    simp [copies]

structure Batch (p : Profile) (w : ℕ → ℕ) where
  ops : ∀ n, List Bool → Ops p (w n)
  generate : Gen (fun n bs => ins (ops n bs))

namespace Batch

def nil : Batch p w := ⟨fun _ _ => [],Gen.fixed []⟩

def single (g : Gate p w) : Batch p w :=
  ⟨fun n _ => [g.op n],g.generate.congr (fun _ _ => by simp [ins])⟩

def append (a b : Batch p w) : Batch p w :=
  ⟨fun n bs => a.ops n bs ++ b.ops n bs,
    (a.generate.append b.generate).congr (fun _ _ => by simp [ins])⟩

def times (v : Repeater f) (a : Batch p w) : Batch p w :=
  ⟨fun n bs => copies (f n) (a.ops n bs),
    (v.build a.generate).congr (fun _ _ => (flatMap_copies ..).symm)⟩

section
variable {r : ℕ}

def extend {k : ℕ} (h : r ≤ k) : Op p (r+1) → Op p (k+1)
  | .shared => .shared
  | .privateHash => .privateHash
  | .tap j i => .tap j (Fin.castLE (Nat.succ_le_succ h) i)
  | .drive s j i => .drive s j (Fin.castLE (Nat.succ_le_succ h) i)
  | .localGate g =>
    let up := Fin.castLE (Nat.succ_le_succ h)
    .localGate (match g with
      | .x i => .x (up i)
      | .cx i j => .cx (up i) (up j)
      | .ccx i j l => .ccx (up i) (up j) (up l)
      | .had i => .had (up i)
      | .t i => .t (up i)
      | .tdg i => .tdg (up i)
      | .read x i => .read x (up i)
      | .swap x y i => .swap x y (up i))

theorem extend_instruction {k : ℕ} (h : r ≤ k) (g : Op p (r+1)) :
    instruction (extend h g) = instruction g := by
  cases g with
  | localGate g => cases g <;> rfl
  | shared | privateHash | tap => rfl
  | drive s => cases s <;> rfl

theorem extend_ins {k : ℕ} (h : r ≤ k) (l : Ops p r) :
    ins (l.map (extend h)) = ins l := by
  simp [ins,List.flatMap_map,extend_instruction]

variable {S : Type} (t : Scan S (Op p (r+1)))

def assemble : Scan S (Token p) :=
  ⟨t.start,t.update,fun s b => ins (t.emit s b),(3*r+3)*t.width,
    fun s b => (Assembler.ins_le _).trans (Nat.mul_le_mul_left _ (t.fit s b))⟩

theorem assemble_words (s : S) (bs : List Bool) :
    (assemble t).words s bs = ins (t.words s bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [Scan.words,Scan.words,ih]
    simp only [assemble,ins,List.flatMap_append]

def packet [Fintype S] (h : ∀ n, r ≤ w n) : Batch p w :=
  ⟨fun n bs => (t.words t.start bs).map (extend (h n)),
    (assemble t).generate.congr (fun _ _ => by rw [extend_ins]; exact assemble_words ..)⟩

def fixed (h : ∀ n, r ≤ w n) (l : Ops p r) : Batch p w :=
  ⟨fun n _ => l.map (extend (h n)), (Gen.fixed (ins l)).congr fun _ _ => (extend_ins ..).symm⟩

end
end Batch
end
end Frodo.Security.SeedOnly.UniformGate.Routed
