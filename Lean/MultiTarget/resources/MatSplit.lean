import MatListing
import MatHeaderTwoLevel

/-! # Splitting a reversible monitor into two-level gates

The public and private query operations stay in place. Each fixed
unitary is replaced by a list of gates acting on at most two basis
labels. The controls can involve the entire register. This bounds
the size of the resulting list, excluding the cost of implementing
one such rotation and representing its coefficients. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
open Frodo Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins RewindAmplify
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

inductive Atom (p : Profile) (n : ℕ)
  | plain (op : Op p n)
  | pair (rotation : TwoLevel.Step (Register p n))

def Atom.widen : Atom p n → Instruction p n
  | .plain op => .plain op
  | .pair g => .fixed g.gate

def emit (xs : List (Atom p n)) : Program p (Register p n) :=
  lower (xs.map Atom.widen)

def splitOne : Instruction p n → List (Atom p n)
  | .plain op => [.plain op]
  | .fixed U => (TwoLevel.split U).map Atom.pair

def split (xs : List (Instruction p n)) := xs.flatMap splitOne

private theorem rotations (h : Tape p) (T : Table p)
    (xs : List (TwoLevel.Step (Register p n))) :
    Assembly.gate h T (emit (xs.map Atom.pair)) = TwoLevel.run xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.gate.trans (Assembly.gate h T (emit (xs.map Atom.pair))) = _
    rw [ih]
    rfl

theorem split_ok (h : Tape p) (T : Table p) (xs : List (Instruction p n)) :
    Assembly.gate h T (emit (split xs)) = Assembly.gate h T (lower xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have one : Assembly.gate h T (emit (splitOne a)) =
        Assembly.gate h T (lowerOne a) := by
      cases a with
      | plain => rfl
      | fixed U =>
        rw [splitOne,rotations,TwoLevel.split_ok]
        rfl
    change Assembly.gate h T (lower ((splitOne a ++ split xs).map Atom.widen)) = _
    rw [List.map_append,gate_append]
    exact congrArg₂ LinearIsometryEquiv.trans one ih

def dimension (p : Profile) (n : ℕ) := Fintype.card (Register p n)

private theorem one_length (x : Instruction p n) :
    (splitOne x).length ≤ dimension p n * dimension p n := by
  cases x with
  | plain g =>
    have pos : 0 < dimension p n := Fintype.card_pos_iff.mpr ⟨initial p n⟩
    exact Nat.mul_pos pos pos
  | fixed U =>
    rw [splitOne,List.length_map]
    exact TwoLevel.split_bound U

theorem split_length (xs : List (Instruction p n)) :
    (split xs).length ≤ xs.length * (dimension p n * dimension p n) := by
  induction xs with
  | nil => simp [split]
  | cons a xs ih =>
    change (splitOne a ++ split xs).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (one_length a)

structure SplitPiece (p : Profile) (n : ℕ) where
  before : List (Atom p n)
  test : List (Op p n)
  after : List (Atom p n)

structure SplitListing (p : Profile) (n q : ℕ) where
  boot : List (Atom p n)
  cells : Fin q → SplitPiece p n
  tail : List (Op p n)
  signal : Fin n

def splitPiece (x : Piece p n) : SplitPiece p n :=
  ⟨split x.before, x.test, split x.after⟩

def expand (L : Listing p n q) : SplitListing p n q :=
  ⟨split L.boot, fun i => splitPiece (L.cells i), L.tail, L.signal⟩

def SplitPiece.cell (x : SplitPiece p n) (s : Fin n) : Assembly.Cell p (Register p n) where
  before := emit x.before
  test := block x.test
  oracle := emit x.after
  ready := probeBit p s

def SplitListing.script (L : SplitListing p n q) : Assembly.Script p (Register p n) where
  initial := initial p n
  boot := emit L.boot
  cells := List.ofFn fun i => (L.cells i).cell L.signal
  decide := block L.tail
  event := probeBit p L.signal

def split_script (L : Listing p n q) := (expand L).script

variable {I J M : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    {e : Assembly.Layout wt B (Register p n)} {h : Tape p} {T : Table p} {m : J → M}

private theorem cell_ok (s : Fin n) (x : Piece p n) (z : Probe I J M)
    (ok : BasisMatches e h T m z (cell s x)) :
    BasisMatches e h T m z ((splitPiece x).cell s) := by
  simp only [BasisMatches,SplitPiece.cell,splitPiece]
  rw [split_ok h T x.before,split_ok h T x.after]
  exact ok

theorem split_parts (L : Listing p n q) {P : Public.Plan I J M}
    (ok : BasisParts e h T m P (script L)) :
    BasisParts e h T m P (split_script L) := by
  refine ⟨?_,?_,ok.decision⟩
  · simp only [split_script,SplitListing.script,expand]
    rw [split_ok h T L.boot]
    exact ok.start
  · have src := ok.probes
    simp only [script] at src
    simp only [split_script,SplitListing.script,expand]
    have len : P.probes.length = q := by simpa using src.length_eq
    apply List.forall₂_of_length_eq_of_get (by simp [len])
    intro i hi hj
    have lt : i < q := by rwa [←len]
    have eq := src.get hi (by simp [lt])
    simp only [List.get_eq_getElem,List.getElem_ofFn] at eq ⊢
    exact cell_ok L.signal (L.cells ⟨i,lt⟩) _ eq

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
