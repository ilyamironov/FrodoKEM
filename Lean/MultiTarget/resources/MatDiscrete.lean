import MatSplit
import MatCarry

/-! Exact gate synthesis and parsing are separate obligations. A
replacement is checked only for fixed blocks that occur in the given
listing. Query operations and membership tests pass through unchanged. -/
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
namespace Circuit
variable {n q : ℕ}


abbrev Synthesis (p : Profile) (n : ℕ) :=
  Unitary (Register p n) → List (Local (Header p) n)

variable (s : Synthesis p n)

def replace : Instruction p n → List (Op p n)
  | .plain g => [g]
  | .fixed U => (s U).map Op.localGate

def Fits (xs : List (Instruction p n)) : Prop :=
  ∀ U, Instruction.fixed U ∈ xs → ∀ (h : Tape p) (T : Table p),
    Assembly.gate h T (block ((s U).map Op.localGate)) = U

theorem replace_ok (xs : List (Instruction p n)) (ok : Fits s xs) (h : Tape p) (T : Table p) :
    Assembly.gate h T (block (xs.flatMap (replace s))) = Assembly.gate h T (lower xs) := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    have one : Assembly.gate h T (block (replace s g)) =
        Assembly.gate h T (lowerOne g) := by
      cases g with
      | plain op => rfl
      | fixed U => exact ok U (List.mem_cons_self ..) h T
    have tail := ih fun U hx => ok U (List.mem_cons_of_mem g hx)
    rw [List.flatMap_cons,←plain,List.map_append,gate_append,plain,plain,one,tail]
    rfl

structure Exact (L : Listing p n q) : Prop where
  boot : Fits s L.boot
  before : ∀ i, Fits s (L.cells i).before
  after : ∀ i, Fits s (L.cells i).after

def segment (i : Fin n) (x : Piece p n) : Segment p n :=
  ⟨x.before.flatMap (replace s),x.test,x.after.flatMap (replace s),i⟩

section
variable (r : Synthesis p (n+1)) (L : Listing p (n+1) q)

def words := Assembler.emit (w:=n)
  ⟨L.boot.flatMap (replace r), List.ofFn (fun i => segment r L.signal (L.cells i)),
    L.tail,L.signal⟩

open Assembly
variable {I J M : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    {l : Layout wt B (Register p (n+1))} {h : Tape p} {T : Table p} {m : J → M}

private theorem step (ok : Exact r L) (i : Fin q) (x : Probe I J M)
    (pre : BasisMatches l h T m x ((splitPiece (L.cells i)).cell L.signal)) :
    BasisMatches l h T m x (Assembler.cell (segment r L.signal (L.cells i))) := by
  simp only [BasisMatches,SplitPiece.cell,splitPiece] at pre
  rw [split_ok h T (L.cells i).before,split_ok h T (L.cells i).after] at pre
  simp only [BasisMatches,Assembler.cell,segment,replace_ok _ _ (ok.before i),
    replace_ok _ _ (ok.after i)]
  exact pre

theorem parse_ok {P : Public.Plan I J M} (ok : Exact r L)
    (parts : BasisParts l h T m P (split_script L)) :
    BasisParts l h T m P (parse n (words r L)) := by
  rw [words,Assembler.parse_emit]
  refine ⟨?_,?_,parts.decision⟩
  · have start := parts.start
    simp only [split_script,SplitListing.script,expand] at start
    rw [split_ok h T L.boot] at start
    simp only [Assembler.script,replace_ok _ _ ok.boot]
    exact start
  · have src := parts.probes
    simp only [split_script,SplitListing.script,expand] at src
    simp only [Assembler.script,List.map_ofFn,Function.comp_def]
    exact Loader.by_index (f:=fun i => (splitPiece (L.cells i)).cell L.signal) src
      (fun i => Assembler.cell (segment r L.signal (L.cells i)))
      (BasisMatches l h T m) (step r L ok)
end

end Circuit
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
