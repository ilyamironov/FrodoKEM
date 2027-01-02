import DirectPrinterProduct
import QAssembler

/-! Gate operands may use any enclosing loop variable. A new loop
translates an indexed sequence directly into an assembler stream. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Indexed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Indexed
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w f : ℕ → ℕ} {d : ℕ}
open Assembler (literal ins instruction)

structure Position (w : ℕ → ℕ) (d : ℕ) where
  wire : ∀ n, Ctx d n → Fin (w n + 1)
  count : Count (fun n c => (wire n c).val)

namespace Position
def zero : Position w d := ⟨fun _ _ => 0, Count.const 0⟩

def last (a : Iterator w) : Position w d :=
  ⟨fun n _ => Fin.last (w n),a.count⟩

variable (i j k : Position w d)

def move (p : Profile) :
    Writer (fun n _ c => Assembler.move (p:=p) (i.wire n c) (j.wire n c) (k.wire n c)) :=
  (Writer.fixed [literal .reset]).append
    (((i.count.print (literal .incA)).append (j.count.print (literal .incB))).append
      (k.count.print (literal .incC)))

def issue (t : Token p) :
    Writer (fun n _ c => Assembler.issue (i.wire n c) (j.wire n c) (k.wire n c) t) :=
  (i.move j k p).append (Writer.fixed [t,literal .reset])
end Position

inductive Gate (p : Profile) (w : ℕ → ℕ) (d : ℕ)
  | x (i : Position w d)
  | cx (i j : Position w d)
  | ccx (i j k : Position w d)
  | had (i : Position w d)
  | t (i : Position w d)
  | tdg (i : Position w d)
  | read (x : Header p) (i : Position w d)
  | swap (x y : Header p) (i : Position w d)
  | shared
  | privateHash

namespace Gate

def op (n : ℕ) (c : Ctx d n) : Gate p w d → Op p (w n+1)
  | .x i => .localGate (.x (i.wire n c))
  | .cx i j => .localGate (.cx (i.wire n c) (j.wire n c))
  | .ccx i j k => .localGate (.ccx (i.wire n c) (j.wire n c) (k.wire n c))
  | .had i => .localGate (.had (i.wire n c))
  | .t i => .localGate (.t (i.wire n c))
  | .tdg i => .localGate (.tdg (i.wire n c))
  | .read hx i => .localGate (.read hx (i.wire n c))
  | .swap hx y i => .localGate (.swap hx y (i.wire n c))
  | .shared => .shared
  | .privateHash => .privateHash

def generate : (g : Gate p w d) → Writer (fun n _ c => instruction (op n c g))
  | .x i => i.issue .zero .zero (literal .flip)
  | .cx i j => i.issue j .zero (literal .cx)
  | .ccx i j k => i.issue j k (literal .ccx)
  | .had i => i.issue .zero .zero (literal .had)
  | .t i => i.issue .zero .zero (literal .t)
  | .tdg i => i.issue .zero .zero (literal .tdg)
  | .read hx i => i.issue .zero .zero (.read,hx,(initial p 0).1)
  | .swap hx y i => i.issue .zero .zero (.swap,hx,y)
  | .shared => Writer.fixed [literal .expand,literal .reset]
  | .privateHash => Writer.fixed [literal .hash,literal .reset]

def sequence : (l : List (Gate p w d)) →
    Writer (fun n _ c => ins (l.map (op n c)))
  | [] => Writer.fixed []
  | g :: gs => ((generate g).append (sequence gs)).congr fun _ _ _ => by
      simp [ins]
end Gate

abbrev Block (p : Profile) (w : ℕ → ℕ) (d : ℕ) :=
  ∀ n, List Bool → Ctx d n → List (Op p (w n+1))

def Program (x : Block p w d) := Writer (fun n bs c => ins (x n bs c))

abbrev Table (p : Profile) (w f : ℕ → ℕ) (d : ℕ) :=
  ∀ n, List Bool → Ctx d n → Fin (f n) → List (Op p (w n+1))

namespace Program

def sequence (l : List (Gate p w d)) :
    Program (fun n _ (c : Ctx d n) => l.map (Gate.op n c)) := Gate.sequence l

def append {x y : Block p w d} (a : Program x) (b : Program y) :
    Program (fun n bs c => x n bs c ++ y n bs c) :=
  (Writer.append a b).congr fun _ _ _ => by simp [ins]

theorem ins_flatten {q : ℕ} (xs : List (List (Op p (q+1)))) :
    (xs.map ins).flatten = ins xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.flatten_cons,List.flatten_cons,ih]; simp [ins]

def tabulate (a : Iterator f) (x : Table p w f d)
    (body : ∀ {r} (ρ : Fin d → Fin r) (i : Index f r), Count (values i) →
      Program (fun n bs (c : Ctx r n) => x n bs (c ∘ ρ) (i n c))) :
    Program (fun n bs (c : Ctx d n) => (List.ofFn (x n bs c)).flatten) :=
  (a.loop (x:=fun n bs (c : Ctx d n) i => ins (x n bs c i)) body).congr fun n bs c => by
    rw [← ins_flatten,List.map_ofFn]; rfl

def close {x : Block p w 0} (a : Program x) :
    Gen (fun n bs => ins (x n bs Fin.elim0)) := Writer.close a

end Program
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Indexed
