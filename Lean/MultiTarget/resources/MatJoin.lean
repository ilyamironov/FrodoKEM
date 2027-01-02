import MatPrefix
import MatListing
import MatPlace
import MatLargerTest

/-! One reversible monitor on one wire layout. Oracle calls and all
event tests use the parser's operations. Fixed blocks select a unitary
by the data loaded at initialization. -/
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

open Assembly Fetch
variable {a : ℕ} {I J M : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (e : Fin a ≃ Location p)

abbrev dim (a w : ℕ) := space (a+w+1)

def ops (U : Loader.Mem p → Unitary (Register p (w+1))) : List (Circuit.Instruction p (dim a w)) :=
  [.fixed (Detect.larger (Place.select (Fetch.view p a w) (fun d => U (memory e d))))]

def inspect (E : Loader.Mem p → Finset (Register p (w+1))) : List (Op p (dim a w)) :=
  Detect.detector (n:=a+(w+1)) (Place.eventSet (Fetch.view p a w) (fun d => E (memory e d)))

def piece (V : Loader.Mem p → OpCell (Register p (w+1))) : Piece p (dim a w) where
  before := ops e fun d => (V d).before
  test := inspect (a:=a) (w:=w) e fun d => (V d).ready
  after := ops e fun d => (V d).oracle

def listing (V : Loader.Mem p → LocalPlan (Register p (w+1)) q) : Listing p (dim a w) q where
  boot := (beginOps e w).map Circuit.Instruction.plain ++ ops e fun d => (V d).boot
  cells i := piece e fun d => (V d).cells i
  tail := inspect (a:=a) (w:=w) e fun d => (V d).event
  signal := Detect.flag (a+w+1)

variable (h : Tape p) (T : Table p) (l : Layout wt B (Register p (w+1)))

def layout : Layout wt B (Register p (dim a w)) :=
  Detect.extendLayout (Place.whereAt (Fetch.view p a w) (saved e h T) l)

theorem ops_ok (V : Unitary I) (U : Loader.Mem p → Unitary (Register p (w+1)))
    (ok : BasisGate l V (U (Loader.loaded h T))) :
    BasisGate (layout e h T l) V (Assembly.gate h T (lower (ops e U))) := by
  apply Detect.larger_gate
  exact Place.gate_ok (Fetch.view p a w) (saved e h T) l V (fun d => U (memory e d))
    (by simpa only [memory_saved] using ok)

theorem inspect_ok (S : Finset I) (E : Loader.Mem p → Finset (Register p (w+1)))
    (ok : BasisTest l S (LinearIsometryEquiv.refl ℂ _) (E (Loader.loaded h T))) :
    BasisTest (layout e h T l) S (Assembly.gate h T (block (inspect (a:=a) (w:=w) e E)))
      (probeBit p (Detect.flag (a+w+1))) := by
  apply Detect.larger_test
  exact Place.test_ok (Fetch.view p a w) (saved e h T) l S (fun d => E (memory e d))
    (by simpa only [memory_saved] using ok)

theorem init_ok (U : Loader.Mem p → Unitary (Register p (w+1))) (v : State I)
    (ok : prepared (U (Loader.loaded h T)) (initial p _) = l.pack v) :
    prepared (Assembly.gate h T
      (lower ((beginOps e w).map Circuit.Instruction.plain ++ ops e U))) (initial p (dim a w)) =
      (layout e h T l).pack v := by
  have start := Place.start_ok (Fetch.view p a w) (saved e h T) l (fun d => U (memory e d)) (initial p _) v
    (by simpa only [memory_saved] using ok)
  rw [gate_append,plain,prepared,LinearIsometryEquiv.trans_apply]
  exact (congrArg (Assembly.gate h T (lower (ops e U))) (begin_ok e h T w)).trans
    (Detect.larger_start _ _ _ _ start)

theorem piece_ok (m : J → M) (x : Probe I J M) (V : Loader.Mem p → OpCell (Register p (w+1)))
    (test : (V (Loader.loaded h T)).test = LinearIsometryEquiv.refl ℂ _)
    (ok : Lines l m x (V (Loader.loaded h T))) :
    BasisMatches (layout e h T l) h T m x (cell (Detect.flag (a+w+1)) (piece e V)) := by
  refine ⟨ops_ok e h T l _ (fun d => (V d).before) ok.1,
    ops_ok e h T l _ (fun d => (V d).oracle) ok.2.1,
    inspect_ok e h T l _ (fun d => (V d).ready) ?_⟩
  rw [←test]; exact ok.2.2

theorem listing_ok (m : J → M) (P : Public.Plan I J M) (V : Loader.Mem p → LocalPlan (Register p (w+1)) q)
    (tests : ∀ i, ((V (Loader.loaded h T)).cells i).test = LinearIsometryEquiv.refl ℂ _)
    (last : (V (Loader.loaded h T)).decide = LinearIsometryEquiv.refl ℂ _)
    (ok : LocalParts l m P (initial p _) (V (Loader.loaded h T))) :
    BasisParts (layout e h T l) h T m P (script (listing e V)) := by
  constructor
  · exact init_ok e h T l (fun d => (V d).boot) _ ok.start
  · exact Loader.by_index ok.probes
      (fun i => cell (Detect.flag (a+w+1)) (piece e (fun d => (V d).cells i)))
      (BasisMatches (layout e h T l) h T m)
      (fun i x pre => piece_ok e h T l m x (fun d => (V d).cells i) (tests i) pre)
  · refine inspect_ok e h T l _ (fun d => (V d).event) ?_
    rw [←last]; exact ok.decision

end Circuit
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
