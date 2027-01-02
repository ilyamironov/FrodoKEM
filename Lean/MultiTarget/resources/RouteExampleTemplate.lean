import RouteExampleSource

/-! A variable-width template that agrees instruction by instruction
with the physical listing. The final test uses the output work bit and
the response flag. The blank probe bit lies at the end of the growing
register, so every probe needs a growing cursor movement. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Example
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open SparseDB QuantumSparseStorage.SlotGates
open Source.Translate (spill Command)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {u c q k : ℕ → ℕ}

abbrev width (p : Profile) (q : ℕ → ℕ) (n : ℕ) := Physical.wires p n (q n)
abbrev room (p : Profile) (q : ℕ → ℕ) (n : ℕ) :=
  Physical.extra p n (addressWidth p) (2*(q n+q n)) 0 0

def widths (p : Profile) (t : Repeater q) : Repeater (width p q) := by
  have eq : width p q = (fun n =>
      (spill p + (n+1)) + (1+(8*p.secBytes+
        (2*(q n+q n)+2)*(1+(addressWidth p+(1+8*p.seedSEBytes)))))) := by
    funext n
    simp [width,Physical.wires,Physical.size,Physical.extra,Physical.tableWidth,
      Source.Translate.width]
  rw [eq]
  let slots := ((Repeater.const 2).mul (t.add t)).add (.const 2)
  let table := slots.mul (.const (1+(addressWidth p+(1+8*p.seedSEBytes))))
  exact ((Repeater.const (spill p)).add (Repeater.size.add (.const 1))).add
    ((Repeater.const 1).add ((Repeater.const (8*p.secBytes)).add table))

def first (p : Profile) (q : ℕ → ℕ) : Position (width p q) :=
  ⟨fun n => Fin.castAdd (room p q n+1) (Fin.natAdd (spill p) (0 : Fin (n+1))),
    Repeater.const (spill p)⟩

def flag (p : Profile) (q : ℕ → ℕ) : Position (width p q) :=
  ⟨fun n => Fin.natAdd (Source.Translate.width p n) (0 : Fin (room p q n+1)),
    (Repeater.const (spill p)).add (Repeater.size.add (.const 1))⟩

inductive Kind
  | flip | had | t | tdg | expand

def Kind.op (p : Profile) : Kind → Source.Opcode p
  | .flip => .x
  | .had => .had
  | .t => .t
  | .tdg => .tdg
  | .expand => .expand

def Kind.target (p : Profile) (q : ℕ → ℕ) : Kind → Gate p (width p q)
  | .flip => .x (first p q)
  | .had => .had (first p q)
  | .t => .t (first p q)
  | .tdg => .tdg (first p q)
  | .expand => .shared

def Kind.command (n : ℕ) : Kind → Command n
  | .flip => .action (.flip 0)
  | .had => .action (.had 0)
  | .t => .action (.t 0)
  | .tdg => .action (.tdg 0)
  | .expand => .expand

variable (p : Profile) (b : Kind) (r : Repeater k) (t : Repeater q)

def template : Template p (width p q) :=
  let last := Position.last (widths p t)
  { start := (Batch.single (b.target p q)).times r
    boot := .nil
    pre := .nil
    post := .nil
    test := .nil
    tail := (Batch.single (.cx (first p q) last)).append
      (.single (.ccx (first p q) (flag p q) last))
    probeBit := last
    finalBit := last }

theorem blank {w : ℕ} (d : ℕ) : sweep (p:=p) (w:=w) (fun _ => []) d = [] := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem decode (n m : ℕ) :
    Source.Translate.decode (List.replicate m (b.op p)) (Source.start p n 1) =
      some (List.replicate m (b.command n),0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,Source.Translate.decode,List.replicate_succ]
    have e : Source.Translate.next (Source.start p n 1) (b.op p) =
        some (some (b.command n),Source.start p n 1) := by cases b <;> rfl
    rw [e]
    simp only [show (Source.start p n 1).skip = false from rfl,Bool.false_eq_true,
      ↓reduceIte,Option.bind_eq_bind,Option.bind_some,ih]
    rfl

theorem layout (n d : ℕ) (bs : List Bool) :
    listing ((template p b r t).pieces n bs) d (q n+q n) =
      Physical.listing p (addressWidth p) (q n+q n) 0
        (List.replicate (k n) (b.command n)) 0 := by
  have eq : (b.target p q).op n =
      Physical.Suffix.push p (room p q n+1) (b.command n) := by cases b <;> rfl
  unfold listing Physical.listing
  simp only [Template.pieces,template,segment,Batch.times,Batch.single,Batch.nil,
    Option.isSome,↓reduceIte,blank,List.append_nil,List.ofFn_const,List.map_replicate,copies_single]
  rw [eq]
  rfl

theorem compiled (n d : ℕ) (bs : List Bool) :
    Physical.compile n (q n) (List.replicate (k n) (b.op p)) =
      some (emit ((template p b r t).pieces n bs) d (q n+q n)) := by
  rw [Physical.compile,decode,emit,layout]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Example
