import MatMachine
import MatSplitCost
import PhysFinite

/-! # A finite printer for a fixed pulse format

The tape contains a signal wire, a boot stream, two delimiters per
probe, and a final delimiter followed by the decision test. A data
symbol carries one operation or one two-level step. A test symbol
carries one operation. The alphabet is the union of the symbols used
over all inputs. Parsing uses the symbols themselves and needs no
input table.

The finite control of the printer contains that table. The input
space, wire count and probe count are fixed. No bound on the size
of the finite control as those parameters vary is claimed. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.PulseTape
open Frodo QuantumPuncture Simulation UniformCircuit
open Frodo.KEM (Profile)
open TwoLevel
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q : ℕ}

inductive Symbol (p : Profile) (n : ℕ)
  | data (g : Circuit.Atom p n)
  | test (g : Op p n)
  | signal (i : Fin n)
  | probe
  | pivot
  | finish

def row (c : Circuit.SplitPiece p n) : List (Symbol p n) :=
  .probe :: (c.before.map Symbol.data ++
    (c.test.map Symbol.test ++ (.pivot :: c.after.map Symbol.data)))

def encode (l : Circuit.SplitListing p n q) : List (Symbol p n) :=
  .signal l.signal :: (l.boot.map Symbol.data ++
    ((List.ofFn l.cells).flatMap row ++ (.finish :: l.tail.map Symbol.test)))

private structure Fields (p : Profile) (n : ℕ) where
  data : List (Circuit.Atom p n)
  test : List (Op p n)
  after : List (Circuit.Atom p n)
  cells : List (Circuit.SplitPiece p n)
  tail : List (Op p n)

private def idle (cells : List (Circuit.SplitPiece p n)) (tail : List (Op p n)) :
    Fields p n := ⟨[],[],[],cells,tail⟩

/-- Decode from the right so that each instruction can be prepended. -/
private def read : List (Symbol p n) → Fields p n
  | [] | .signal _ :: _ => idle [] []
  | .data g :: xs => let r := read xs; { r with data := g :: r.data }
  | .test g :: xs => let r := read xs; { r with test := g :: r.test }
  | .pivot :: xs => let r := read xs; { r with data := [], after := r.data }
  | .probe :: xs =>
    let r := read xs
    idle (⟨r.data,r.test,r.after⟩ :: r.cells) r.tail
  | .finish :: xs => idle [] (read xs).test

private theorem read_data (xs : List (Circuit.Atom p n)) (ys : List (Symbol p n)) :
    read (xs.map Symbol.data ++ ys) = { read ys with data := xs ++ (read ys).data } := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.cons_append,read,ih]; rfl

private theorem read_test (xs : List (Op p n)) (ys : List (Symbol p n)) :
    read (xs.map Symbol.test ++ ys) = { read ys with test := xs ++ (read ys).test } := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.cons_append,read,ih]; rfl

private theorem read_rows (cs : List (Circuit.SplitPiece p n)) (ts : List (Op p n)) :
    read (cs.flatMap row ++ (.finish :: ts.map Symbol.test)) = idle cs ts := by
  induction cs with
  | nil =>
    rw [List.flatMap_nil,List.nil_append,read,←List.append_nil (ts.map Symbol.test),read_test]
    simp only [read,idle,List.append_nil]
  | cons c cs ih =>
    rw [List.flatMap_cons,List.append_assoc,row,List.cons_append,read]
    simp only [List.append_assoc,List.cons_append,read_data,read_test,read,ih,idle,List.append_nil]

def parseRaw : List (Symbol p n) → Option (Assembly.Script p (Register p (Pulse.width n)))
  | .signal i :: xs =>
    let r := read xs
    some ⟨initial p _, MachineCode.stream r.data, r.cells.map (MachineCode.cell i),
      block (r.tail.map Pulse.bump), probeBit p (Pulse.pos i)⟩
  | _ => none

theorem parse_encode (l : Circuit.SplitListing p n q) :
    parseRaw (encode l) = some (MachineCode.script l) := by
  simp only [parseRaw,encode,read_data,read_rows,idle,List.append_nil,
    MachineCode.script,List.map_ofFn,Function.comp_def]

private theorem rows_size (cs : Fin q → Circuit.SplitPiece p n) :
    ((List.ofFn cs).flatMap row).length =
      (∑ i, ((cs i).before.length + (cs i).test.length + (cs i).after.length)) + 2*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,ih,Fin.sum_univ_succ]
    simp only [row,List.length_cons,List.length_append,List.length_map]
    omega

theorem encode_size (l : Circuit.SplitListing p n q) :
    (encode l).length = l.size + 2*q + 2 := by
  simp only [encode,Circuit.SplitListing.size,List.length_cons,List.length_append,
    List.length_map,rows_size]
  omega

variable {X : Type} [Finite X] (L : X → Circuit.SplitListing p n q)

def used : Finset (Symbol p n) :=
  letI := Fintype.ofFinite X
  Finset.univ.biUnion fun x => (encode (L x)).toFinset

abbrev Alphabet := ↥(used L)

theorem occurs (s : Symbol p n) : s ∈ used L ↔ ∃ x, s ∈ encode (L x) := by
  let _ := Fintype.ofFinite X
  simp [used]

def tape (x : X) : List (Alphabet L) :=
  (encode (L x)).attach.map fun s => ⟨s.val,(occurs L s.val).mpr ⟨x,s.property⟩⟩

def parse (xs : List (Alphabet L)) := parseRaw (xs.map Subtype.val)

theorem tape_size (x : X) : (tape L x).length = (L x).size + 2*q + 2 := by
  rw [tape,List.length_map,List.length_attach,encode_size]

theorem roundtrip (x : X) : parse L (tape L x) = some (MachineCode.script (L x)) := by
  simp only [parse,tape,List.map_map,Function.comp_def,List.attach_map_subtype_val,parse_encode]

variable {N : ℕ} (enc : X → List Bool) (length : ∀ x, (enc x).length = N)
    (inj : Function.Injective enc)

def printer : Uniform (X:=fun _ => X) (fun _ => enc) (fun _ => tape L) :=
  Physical.Printer.byInput enc (tape L) length inj

theorem correct (k : ℕ) (x : X) :
    let P := printer L enc length inj
    let r := P.machine.run k (enc x) (P.time k)
    r.state = none ∧ parse L r.output = some (MachineCode.script (L x)) := by
  have h := (printer L enc length inj).generates k x
  exact ⟨h.1, (congrArg (parse L) h.2).trans (roundtrip L x)⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.PulseTape
