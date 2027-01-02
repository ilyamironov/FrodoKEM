import MatCarry
import MatEmbed
import MatHeaderBump
import MatHeaderProgram
import MatSplit

/-! Lower the pair rotations to local permutations, one controlled
qubit operation and the reverse permutations. The same workspace is
reused for every instruction of every segment. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins RewindAmplify
namespace MachineCode
open TwoLevel Physical.HeaderGate
variable {n q : ℕ}

/-- Keep the header type abstract so the equality test is exactly
the one used by the generic pulse construction. -/
def plan {H : Type} [Fintype H] (s : TwoLevel.Step (Reg H n)) :=
  Pulse.prep s.i s.j

def rotate (s : TwoLevel.Step (Register p n)) :
    Program p (Register p (Pulse.width n)) :=
  let b := block (physical (plan s))
  .seq b (.seq (.block (.fixed (Pulse.spin (Pulse.renamed s).gate))) (.inverse b))

theorem rotate_eq (h : Tape p) (T : Table p) (s : TwoLevel.Step (Register p n)) :
    Assembly.gate h T (rotate s) = Pulse.circuit s := by
  let a := plan s
  have eq : Assembly.gate h T (block (physical a)) = Pulse.perm a := by
    apply LinearIsometryEquiv.ext
    intro v
    rw [physical_eval,Pulse.perm_apply]
  change (Assembly.gate h T (block (physical a))).trans
    ((Pulse.spin (Pulse.renamed s).gate).trans (Assembly.gate h T (block (physical a))).symm) = _
  rw [eq]
  rfl

def single : Circuit.Atom p n → Program p (Register p (Pulse.width n))
  | .plain op => (Pulse.bump op).lower
  | .pair s => rotate s

def stream : List (Circuit.Atom p n) → Program p (Register p (Pulse.width n))
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | g :: gs => .seq (single g) (stream gs)

variable (h : Tape p) (T : Table p)

theorem single_ok (x : Circuit.Atom p n) :
    Along Pulse.embed (Assembly.gate h T (Circuit.lowerOne x.widen))
      (Assembly.gate h T (single x)) := by
  cases x with
  | plain g => exact Pulse.bump_ok h T g
  | pair s =>
    rw [single,rotate_eq]
    exact Pulse.implements s

theorem stream_ok (xs : List (Circuit.Atom p n)) :
    Along Pulse.embed (Assembly.gate h T (Circuit.emit xs)) (Assembly.gate h T (stream xs)) := by
  induction xs with
  | nil => exact fun _ _ ok => ok
  | cons x xs ih => exact (single_ok h T x).then_gate ih

theorem test_ok (xs : List (Op p n)) :
    Along Pulse.embed (Assembly.gate h T (block xs))
      (Assembly.gate h T (block (xs.map Pulse.bump))) := by
  induction xs with
  | nil => exact fun _ _ ok => ok
  | cons x xs ih => exact (Pulse.bump_ok h T x).then_gate ih

def cell (i : Fin n) (x : Circuit.SplitPiece p n) : Assembly.Cell p (Register p (Pulse.width n)) :=
  ⟨stream x.before,block (x.test.map Pulse.bump),stream x.after,probeBit p (Pulse.pos i)⟩

def script (L : Circuit.SplitListing p n q) : Assembly.Script p (Register p (Pulse.width n)) where
  initial := initial p _
  boot := stream L.boot
  cells := List.ofFn fun j => cell L.signal (L.cells j)
  decide := block (L.tail.map Pulse.bump)
  event := probeBit p (Pulse.pos L.signal)

variable {I J M : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (l : Assembly.Layout wt B (Register p n)) (m : J → M)

def embedding := Extend.lift (Pulse.embed_injective _ _) l

theorem cell_ok (i : Fin n) (y : Circuit.SplitPiece p n) (x : Probe I J M)
    (ok : BasisMatches l h T m x (y.cell i)) :
    BasisMatches (embedding l) h T m x (cell i y) :=
  ⟨Extend.gate (Pulse.embed_injective _ _) l (stream_ok h T y.before) ok.1,
   Extend.gate (Pulse.embed_injective _ _) l (stream_ok h T y.after) ok.2.1,
   Extend.test (Pulse.embed_injective _ _) l (test_ok h T y.test) _
     (probeBit p i) (probeBit p (Pulse.pos i)) (fun z => Pulse.probeBit_ok z i) ok.2.2⟩

theorem script_ok (L : Circuit.SplitListing p n q) (P : Public.Plan I J M)
    (ok : BasisParts l h T m P L.script) :
    BasisParts (embedding l) h T m P (script L) := by
  constructor
  · have good := Extend.start (Pulse.embed_injective _ _) l (stream_ok h T L.boot)
      (initial p n) P.input ok.start
    rw [Pulse.embed_initial] at good
    exact good
  · exact Loader.by_index (f:=fun i => (L.cells i).cell L.signal) ok.probes
      (fun i => cell L.signal (L.cells i))
      (BasisMatches (embedding l) h T m) (fun i => cell_ok h T l m _ (L.cells i))
  · exact Extend.test (Pulse.embed_injective _ _) l (test_ok h T L.tail) _
      (probeBit p L.signal) (probeBit p (Pulse.pos L.signal))
      (fun z => Pulse.probeBit_ok z L.signal) ok.decision

end MachineCode
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
