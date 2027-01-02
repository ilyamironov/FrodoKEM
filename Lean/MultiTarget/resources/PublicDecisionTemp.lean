import PublicDecisionPins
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
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


namespace Decision
open UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.PackedDetector (A F)
open Source.Adaptive.Readout.Hardware (route Room0 single)
open Joint.Switch.Focus (missing plan formulaGates fields fields_emit plan_size reverseTag)
open Address (layout pos number)
open Expr (K)
open Formula (Scanned Item)

/-! The temporary bank of the decision circuit follows the actual
scratch of the address circuit. Sum the publicly read expression
sizes instead of allocating by the upper bound. -/
open WideRead.Board
open QuantumSparseStorage.Reversible (layerCost clean_cost)
open Source.Adaptive.Readout.Hardware (single_bits)
open private Address.single_pos from PublicGenTemp

private theorem embed_pos {p : Profile} {u c : ℕ} (w : ℕ) (z : Packet p u c)
    (j : (WideRead.check z w).Room) :
    (detectEmbed z w (.inr (.inr j))).val = A p + ((WideRead.query p w u).bits +
      @Rank.position _ (WideRead.check z w).finite (WideRead.check z w).rank j) := by
  let _ := (WideRead.query p w u).finite
  let _ := (WideRead.query p w u).rank
  let _ := (WideRead.check z w).finite
  let _ := (WideRead.check z w).rank
  change Rank.position (Sum.inr (Sum.inr j) : WideRead.Room z w) = _
  rw [Rank.position_inr, Rank.position_inr, Fintype.card_fin]
  rfl

private theorem embed_eq {p : Profile} {u c : ℕ} (w : ℕ) (z : Packet p u c)
    (j : Room0 (fun _ : Unit => WideRead.detector z (w:=w))) :
    (detectEmbed z w (.inr (.inr j))).val =
      A p + ((WideRead.query p w u).bits + j.val) :=
  (embed_pos w z j).trans (congrArg (fun n => A p + ((WideRead.query p w u).bits+n))
    (Address.single_pos _ j))

variable (x : Input) [∀ i, NeZero (x.u i)]
local notation "In" => PacketBits x.p x.u x.c
local notation "D" => Fin (A x.p)
local notation "Q" i:max => WideRead.query x.p (x.w i) (x.u i)

def temp (i : ℕ) := Address.tempBase.eval x i + (Q i).bits

theorem temp_eq (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
    (j : Room0 (fun _ : Unit => WideRead.detector z (w:=x.w i))) :
    ((WideRead.second (layout x i z)).tmp j).val = temp x i + j.val := by
  change _ = (((Address.first.eval x i + Shadow.fields x.p (x.u i) + Expr.answer.eval x i) +
    1+Source.Adaptive.Readout.PackedDetector.F x.p + Expr.scratch.eval x i)+(Expr.total.eval x i+1))+A x.p+(Q i).bits+j.val
  rw [Address.first_eq,Address.answer_eq]
  change Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i)) + (Shadow.fields x.p (x.u i) +
    Rank.position (det (p:=x.p) (w:=x.w i) (c:=x.c i) (q:=x.q i) (u:=x.u i)
      (detectEmbed z (x.w i) (.inr (.inr j))))) = _
  simp only [det,Rank.position_inr,Rank.position_fin,Fintype.card_unit,Fintype.card_fin,Nat.add_assoc]
  rw [embed_eq (x.w i) z j]
  rfl

def fee (j : Option D) (i : ℕ) : ℕ :=
  j.elim 0 fun t => 2*(WideRead.address (w:=x.w i) (u:=x.u i) t).size + 1

def rowFee (d : ℕ) (j : Option D) : Counter In d (fun i _ _ => fee x j i) := by
  cases j with
  | none => exact Counter.const 0
  | some j =>
    let sz := (Address.address x (d:=d) j).size
    exact (((Counter.const 2).mul sz).add (Counter.const 1)).congr
      (by intro i z r _;rw [plan_size];rfl)

def cost (d : ℕ) : Counter In d (fun i _ _ =>
    layerCost (WideRead.address (p:=x.p) (w:=x.w i) (u:=x.u i))) := by
  let j := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let a := readValue (Option D) (j.add (Counter.const 1))
  let h := a.branchCounter (body:=fun b i _ _ => fee x b i) (rowFee x (d+2))
  refine ((Counter.const (A x.p)).sum h).congr ?_
  intro i z r _
  rw [List.sum_ofFn,layerCost]
  apply Finset.sum_congr rfl
  intro y _
  change fee x (valueAt (Option D) (y.val+1)) i = _
  rw [show y.val+1 = Rank.position (some y) from rfl,valueAt_pos,clean_cost]
  rfl

def scratch (d : ℕ) : Counter In d (fun i _ _ => temp x i) :=
  let bits := ((Counter.const 3).mul (cost x d)).add (Counter.const 2)
  ((number x d Address.tempBase).add bits).congr (by
    intro i z r _
    rw [temp,WideRead.query,single_bits])

end Decision
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
