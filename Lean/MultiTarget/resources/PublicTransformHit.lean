import PublicTransformCode
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Transform
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing fields reverseTag fields_dagger RawGate challenge Challenge)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Bennett (Bin gateCodes)
open Source.Adaptive.Readout.PackedDetector (A F)
open Assembler (literal)
variable {p : Profile} {w u c n : ℕ} {I J : Type}

/-! One fixed-profile challenge template. Only the digest-bank offset,
the postorder scratch base, and the public challenge window change
from one visit to the next. -/
open Shadow (derive nullField pkPos lastPos blankFinal)
open Readout (Slot)

abbrev Tap (p : Profile) := Fin (A p) ⊕ Fin (Readout.PackedDetector.F p)

def input (u₀ : Fin u) : Tap p → Shadow.Pins p u w
  | .inl i => .inl (Shadow.address p w i)
  | .inr j => .inr (finProdFinEquiv (u₀,j))

def cmp (f : Fin (A p) → Tree (Tap p)) : List (Fin (A p)) → Tree (Tap p)
  | [] => .bit true
  | i::l => .join .and (.join .eq (.var (.inl i)) (f i)) (cmp f l)

def blanks : List (Fin (Readout.PackedDetector.F p)) → Tree (Tap p)
  | [] => .bit true
  | i::l => .join .and (.join .eq (.var (.inr i)) (.bit (privateCode p (nullField p) i))) (blanks l)

def key (a : Challenge p) (i : Fin (A p)) : Tree (Tap p) :=
  if h : i.val < Readout.PackedDetector.F p then .var (.inr ⟨_,h⟩)
  else .bit (privateAddr p (derive (nullField p) a.2.2.2.2 a.1) i)

def final (a : Challenge p) : Figure5QuantumCPA.Final p :=
  (a.2.2.2.1,a.1,TwoMarks.pad a.2.1 a.2.2.2.2)

def shape (a : Challenge p) : Tree (Tap p) :=
  let deriveTest := cmp (key a) (List.finRange _)
  let finalTest := cmp (fun i => .bit (privateAddr p (.inr (.inr (final a))) i)) (List.finRange _)
  let inactiveD := Readout.Bennett.Formula.join (I:=Tap p) .or
    (.var (.inl (pkPos p))) (.var (.inl (lastPos p)))
  let inactiveF := Readout.Bennett.Formula.join (I:=Tap p) .eq
    (.var (.inl (lastPos p))) (.bit false)
  .join .or (.join .or deriveTest finalTest)
    (.join .or
      (.join .and inactiveD
        (.join .and (blanks (List.finRange _))
          (.bit (decide ((nullField p,Vector.replicate _ 0) = (a.2.2.2.2,a.1))))))
      (.join .and inactiveF (.bit (decide (blankFinal p = final a)))))

theorem cmp_rename (i : Fin u) (f : Fin (A p) → Tree (Tap p)) (g : Fin (A p) → Shadow.Expr p u w)
    (hf : ∀ j, rename (input i) (f j) = g j) (l : List (Fin (A p))) :
    rename (input i) (cmp f l) = Shadow.compare g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cmp,Shadow.compare,rename,rename,ih,hf]
    rfl

theorem blanks_rename (i : Fin u) (l : List (Fin (Readout.PackedDetector.F p))) :
    rename (input (w:=w) i) (blanks l) = Shadow.blankDigest i l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [blanks,Shadow.blankDigest,rename,ih]
    rfl

theorem shape_eq (z : Packet p u c) (j : Readout.Slot u c) :
    rename (input (w:=w) j.1) (shape (challenge z j.1 j.2)) = Shadow.totalHit z j := by
  have first (a : Fin (A p)) :
      rename (input (w:=w) j.1) (key (challenge z j.1 j.2) a) = Shadow.key z j a := by
    unfold key Shadow.key
    split <;> rfl
  have second (a : Fin (A p)) :
      rename (input (p:=p) (w:=w) j.1)
        (.bit (privateAddr p (.inr (.inr (final (challenge z j.1 j.2)))) a)) =
        .bit (privateAddr p (Shadow.finishKey z j) a) := rfl
  simp only [shape,Shadow.totalHit,Shadow.hit,rename,cmp_rename _ _ _ first,
    cmp_rename _ _ _ second,blanks_rename]
  rfl

def stride (p : Profile) := 8*A p+4*Readout.PackedDetector.F p+17

theorem hitSize (z : Packet p u c) (j : Readout.Slot u c) :
    (Shadow.totalHit (w:=w) z j).nodes = stride p := by
  have h (i) : (Shadow.key z j i : Shadow.Expr p u w).nodes = 1 := by
    unfold Shadow.key
    split <;> rfl
  simp only [Shadow.totalHit,Shadow.hit,Shadow.inactiveD,Shadow.inactiveF,
    Readout.Bennett.Formula.nodes,Shadow.compare_nodes _ h,
    Shadow.compare_nodes (w:=w) (u:=u) (fun i => .bit (privateAddr p (Shadow.finishKey z j) i))
      (fun _ => rfl),Shadow.blank_nodes,List.length_finRange,stride]
  omega

end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
