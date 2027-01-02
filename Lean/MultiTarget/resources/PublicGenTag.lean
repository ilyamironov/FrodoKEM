import PublicGenExtract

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
set_option maxHeartbeats 130000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! History part of the compact selector seed. Split the wire's rank
into a history slot and a bit within its tag, then address the bits of
the physical record directly. Slots beyond the padded history are zero. -/
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive.Readout (Rank compress)
open Source.Adaptive.Readout.Record (Parts code project)
open Source.Adaptive.Readout.Packed (TagPin tagGate tagTest part tap prime rows)
open Formula (Item)

private def partOffset {p : Profile} : Parts p → Expr
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1+(1+(Expr.frame+0))
  | .inr (.inr (.inr (.inl j))) => 1+(1+((Expr.frame+(Expr.w+1))+Expr.lit j.val))
  | .inr (.inr (.inr (.inr j))) =>
    1+((1+((Expr.frame+(Expr.w+1))+(1+Expr.addr)))+Expr.lit j.val)

variable (x : Input) {d : ℕ}
    {v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (idx : Counter (PacketBits x.p x.u x.c) d v)
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p

private theorem offset_eq (i : ℕ) (a : Parts x.p) :
    (partOffset a).eval x i = (project (x.w i) a).val := by
  rcases a with _|_|_|j|j <;> rfl

private def blank : Item In d Z := Item.bit G (Read.const false)

private def tapItem (a : Parts x.p) : Item In d Z :=
  let loc := (Address.number x d (partOffset a)).add ((Address.number x d Expr.entry).mul idx)
  let value := code (compress (Physical.emptyEntry x.p 0)) a
  Item.lut G (Read.const (fun b _ _ => value ^^ b)) (Item.leaf G loc) (blank x) (blank x)

private def slotItem : TagPin x.p → Item In d Z
  | .inl j => Item.lut G (Read.const (tagTest j)) (tapItem x idx (.inl ()))
      (tapItem x idx (.inr (.inl ()))) (tapItem x idx (.inr (.inr (.inl ()))))
  | .inr (.inl j) => tapItem x idx (.inr (.inr (.inr (.inl j))))
  | .inr (.inr j) =>
    match part x.p j with
    | none => blank x
    | some a => tapItem x idx a

def tagItem : Item In d Z :=
  let width := Counter.const (input:=In) (d:=d) (Fintype.card (TagPin x.p))
  let row := idx.div width
  let bit := readValue (TagPin x.p) (idx.mod width)
  Item.choose (Read.lt row (Address.number x d (2*Expr.q)))
    (Item.bind bit (slotItem x row)) (blank x)

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
local notation "atHistory" => history x.p (x.w i) (x.q i) 0
local notation "empty" => Physical.emptyEntry x.p (x.w i)

private theorem tapItem_eq (j : Fin (2*x.q i)) (hj : v i z r = j.val) (a : Parts x.p) :
    (tapItem x idx a).val i z r = plan x.p atHistory (tap empty j a) := by
  change Formula.lut G (fun b _ _ => code (compress empty) a ^^ b)
    (Formula.leaf G ((partOffset a).eval x i + Physical.entryWidth x.p (x.w i) * v i z r))
    (Formula.bit G false) (Formula.bit G false) = _
  rw [hj,offset_eq]
  rfl

private theorem slotItem_eq (j : Fin (2*x.q i)) (hj : v i z r = j.val) (b : TagPin x.p) :
    (slotItem x idx b).val i z r = plan x.p atHistory (tagGate empty j b) := by
  rcases b with b|b|b
  · rw [slotItem,tagGate,plan]
    change Formula.lut G (tagTest b) ((tapItem x idx (.inl ())).val i z r)
      ((tapItem x idx (.inr (.inl ()))).val i z r)
      ((tapItem x idx (.inr (.inr (.inl ())))).val i z r) = _
    rw [tapItem_eq x idx i z r j hj,tapItem_eq x idx i z r j hj,tapItem_eq x idx i z r j hj]
  · exact tapItem_eq x idx i z r j hj _
  · rw [slotItem,tagGate]
    cases part x.p b with
    | none => rfl
    | some a => exact tapItem_eq x idx i z r j hj a

variable [∀ i, NeZero (x.u i)]

theorem tagItem_eq (hr : r.length = d) {k : ℕ} (j : Fin (2*k+2)) (b : TagPin x.p)
    (hj : v i z r = Rank.position (j,b)) :
    (tagItem x idx).val i z r =
      plan x.p atHistory (prime (rows z) empty none (2*x.q i) k (.tag j b)) := by
  subst d
  let width := Fintype.card (TagPin x.p)
  let row := idx.div (Counter.const width)
  have hrow : v i z r / width = j.val := hj ▸ (split_rank j b).1
  have hbit : v i z r % width = Rank.position b := hj ▸ (split_rank j b).2
  change (if decide (v i z r / width < 2*x.q i) then
    (slotItem x row (valueAt (TagPin x.p) (v i z r % width))).val i z r
    else Formula.bit G false) = _
  rw [hrow,hbit,valueAt_pos,prime]
  by_cases h : j.val < 2*x.q i
  · rw [ite_eq_left (decide_eq_true h),dite_eq_left h]
    exact slotItem_eq x row i z r ⟨_,h⟩ hrow b
  · rw [ite_eq_right (by simpa using h),dite_eq_right h]
    rfl

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
