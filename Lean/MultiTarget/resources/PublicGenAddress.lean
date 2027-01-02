import PublicGenCost
import ReaderExprLayer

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
set_option maxHeartbeats 72000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Address arithmetic on the compact board. The addresses do not depend
on the public packet contents, the private answer or the probe index.
Only a user number is dynamic inside an address bit's disjunction. -/

namespace Address
open Source.Adaptive.Readout (Rank)
open Source (Position)
open Source.Adaptive.Readout.Packed (AddrPin)
open Source.Adaptive.Readout.PackedDetector (A F)
open WideRead.Board
open WideRead (Pin user dg live msg saltWire)
open Expr (K)

variable (x : Input) [∀ i, NeZero (x.u i)]
def first := Expr.port+Expr.span
def bankEnd := first+Expr.u*Expr.field
def userBase := bankEnd+2+(Expr.w+1)
def fixedBase := userBase+Expr.u
def outputBase := bankEnd+Expr.answer+1+Expr.field+Expr.scratch+(Expr.total+1)
def tempBase := outputBase+Expr.hash

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
abbrev layout := finalLayout (x.w i) (x.q i) (K x i) z
def pos (j : Pin x.p (x.w i) (x.u i)) := ((layout x i z).src j).val

omit [∀ i, NeZero (x.u i)] in
theorem first_eq : first.eval x i =
    Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i)) := by
  rw [Shadow.raw,← Expr.span_eq]
  rfl

theorem user_eq (j : Fin (x.u i)) :
    pos x i z (user j) = userBase.eval x i + j.val := by
  change _ = ((first.eval x i + Shadow.fields x.p (x.u i)) + 2 + (x.w i+1)) + j.val
  rw [first_eq]
  change Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i)) + (Shadow.fields x.p (x.u i) + Rank.position (recv (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i)
    (.inr (.inr (.inl j))))) = _
  simp only [recv,Rank.position_inl,Rank.position_inr,Rank.position_fin,Fintype.card_fin,Nat.add_assoc]

theorem digest_eq (j : Fin (x.u i)) (b : Fin (Source.Adaptive.Readout.PackedDetector.F x.p)) :
    pos x i z (dg j b) = first.eval x i + (b.val+Source.Adaptive.Readout.PackedDetector.F x.p*j.val) := by
  rw [first_eq]
  rfl

abbrev Static (p : Profile) := Position p ⊕ AddrPin p
def pin {p : Profile} {w u : ℕ} (j : Static p) : Pin p w u :=
  .inl (.inr (.inr (.inr j)))

theorem fixed_eq (j : Static x.p) :
    pos x i z (pin j) = fixedBase.eval x i + Rank.position j := by
  change _ = (((first.eval x i + Shadow.fields x.p (x.u i)) + 2 + (x.w i+1)) +
    x.u i) + Rank.position j
  rw [first_eq]
  change Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i)) + (Shadow.fields x.p (x.u i) + Rank.position (recv (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i) (u:=x.u i)
    (.inr (.inr (.inr j))))) = _
  simp only [recv,Rank.position_inl,Rank.position_inr,Fintype.card_fin,Nat.add_assoc]

omit [∀ i, NeZero (x.u i)] in
theorem answer_eq : Expr.answer.eval x i =
    Fintype.card (Source.Adaptive.Readout.Packed.EndPin x.p (x.w i) (x.u i)) :=
  (Source.Adaptive.Readout.Packed.end_size ..).symm

theorem address_eq (j : Fin (A x.p)) :
    ((WideRead.first (layout x i z)).dst j).val = outputBase.eval x i + j.val := by
  change _ = (((first.eval x i + Shadow.fields x.p (x.u i) + Expr.answer.eval x i) +
    1+Source.Adaptive.Readout.PackedDetector.F x.p + Expr.scratch.eval x i)+(Expr.total.eval x i+1))+j.val
  rw [first_eq,answer_eq]
  change Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i)) + (Shadow.fields x.p (x.u i) +
    Rank.position (det (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i) (u:=x.u i)
      (detectEmbed z (x.w i) (.inl j)))) = _
  simp only [det, Rank.position_inr, Rank.position_fin, Fintype.card_unit, Fintype.card_fin, Nat.add_assoc]
  rfl

end Address
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
