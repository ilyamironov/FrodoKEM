import PublicGenAddress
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
set_option maxHeartbeats 150000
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

private theorem embed_pos {p : Profile} {u c : ℕ} (w : ℕ) (z : Packet p u c)
    (j : (WideRead.query p w u).Room) :
    (detectEmbed z w (.inr (.inl j))).val = A p +
      @Rank.position _ (WideRead.query p w u).finite (WideRead.query p w u).rank j := by
  let _ := (WideRead.query p w u).finite
  let _ := (WideRead.query p w u).rank
  let _ := (WideRead.check z w).finite
  let _ := (WideRead.check z w).rank
  change Rank.position (Sum.inr (Sum.inl j) : WideRead.Room z w) = _
  rw [Rank.position_inr, Rank.position_inl, Fintype.card_fin]

open Source.Adaptive.Readout.Hardware (Room0 single)

private theorem single_pos {I O : Type} [Fintype O] [Rank O]
    (f : O → NormalForm.BitCircuit.Expr I) (j : Room0 f) :
    @Rank.position _ (single f).finite (single f).rank j = j.val := by
  exact Rank.position_fin j

private theorem embed {p : Profile} {u c : ℕ} (w : ℕ) (z : Packet p u c)
    (j : Room0 (WideRead.address (p:=p) (w:=w) (u:=u))) :
    (detectEmbed z w (.inr (.inl j))).val = A p + j.val :=
  (embed_pos w z j).trans (congrArg (A p + ·) (single_pos WideRead.address j))

variable (x : Input) [∀ i, NeZero (x.u i)]
variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
theorem temp_eq (j : Source.Adaptive.Readout.Hardware.Room0 (WideRead.address (p:=x.p) (w:=x.w i) (u:=x.u i))) :
    ((WideRead.first (layout x i z)).tmp j).val =
      tempBase.eval x i + j.val := by
  change _ = (((first.eval x i + Shadow.fields x.p (x.u i) + Expr.answer.eval x i) +
    1+Source.Adaptive.Readout.PackedDetector.F x.p + Expr.scratch.eval x i)+(Expr.total.eval x i+1))+A x.p+j.val
  rw [first_eq,answer_eq]
  change Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i)) + (Shadow.fields x.p (x.u i) +
    Rank.position (det (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i) (u:=x.u i)
      (detectEmbed z (x.w i) (.inr (.inl j))))) = _
  simp only [det, Rank.position_inr, Rank.position_fin, Fintype.card_unit, Fintype.card_fin, Nat.add_assoc]
  rw [embed (x.w i) z j]
  rfl

end Address
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
