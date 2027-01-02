import PublicOutputPolynomial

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
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Expr
def numberOfKeys := 1+2*passes+3*rows
def keyWidth := 6*q+8
def comparisons := numberOfKeys*keyWidth +
  numberOfKeys*(1+16*(keyWidth+1)*numberOfKeys+4*outputCap)
def accessCells := 2*(numberOfKeys*keyWidth+outputCap+outputCap)+3*numberOfKeys+keyWidth

def slotsFor (width limit : Expr) :=
  23+2*port+3*width+5+(cap width limit+1)
def decodeTime (width limit : Expr) := cap width limit * (4*slotsFor width limit)
def decodeCells (width limit : Expr) := cap width limit * slotsFor width limit
def parsers (rate : Expr → Expr → Expr) :=
  rate startupWidth port +
    passes*(rate (selector (2*q)) sweep + rate (selector (2*q)) sweep) +
    rows*(rate detector ops + (rate detector (78*costA)+rate detector (78*costC)))

def directoryTime := 9*outputCap + comparisons + parsers decodeTime
def directorySpace := 2*outputCap + accessCells + parsers decodeCells

variable (x : Input) (i : ℕ)

theorem keys_eq : numberOfKeys.eval x i = (Series.keys (x.q i)).length := by
  rw [Series.keys_length]
  rfl

theorem comparisons_eq : comparisons.eval x i =
    Series.Access.time (x.q i) (Envelope.bound x i) := by
  rw [← outputCap_eq,Series.Access.time,← keys_eq]
  rfl

theorem cells_eq : accessCells.eval x i =
    Series.Access.space (x.q i) (Envelope.bound x i) := by
  rw [← outputCap_eq,Series.Access.space,← keys_eq]
  rfl

open Structural.Control StructPort.Route
theorem slot_eq (width limit : Expr) (hw : 0 < width.eval x i) :
    (slotsFor width limit).eval x i =
      UniformGate.slot x.p (width.eval x i-1) ((cap width limit).eval x i) := by
  rw [UniformGate.slot,Nat.sub_add_cancel hw]
  rfl

theorem reader_bill {width limit : Expr} (xs : List (Op x.p (width.eval x i)))
    (hw : 0 < width.eval x i) (h : xs.length ≤ limit.eval x i) :
    let g := (cap width limit).eval x i
    SynthReader.charge xs g ≤ (decodeTime width limit).eval x i ∧
    (SynthReader.tokens xs).length * UniformGate.slot x.p (width.eval x i-1) g ≤
      (decodeCells width limit).eval x i := by
  have h₁ := (SynthReader.recover_bits _ hw (SynthReader.bits_le xs h)).2
  rw [← cap_eq x i width limit,← slot_eq x i width limit hw] at h₁
  dsimp only
  rw [← slot_eq x i width limit hw]
  exact h₁


theorem directory_limit (m : ℕ) (h : Covers x i m) :
    directoryTime.eval x i ≤ 59522434782328236572776638576828219571200 * m^44 ∧
    directorySpace.eval x i ≤ 14880608695582059107511921868297232353864 * m^44 := by
  have u := majorize x i m h directoryTime
  have v := majorize x i m h directorySpace
  rw [show directoryTime.degree = 44 by decide,
    show directoryTime.sumCoeffs = 59522434782328236572776638576828219571200 by decide] at u
  rw [show directorySpace.degree = 44 by decide,
    show directorySpace.sumCoeffs = 14880608695582059107511921868297232353864 by decide] at v
  exact ⟨u,v⟩

end Expr
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
