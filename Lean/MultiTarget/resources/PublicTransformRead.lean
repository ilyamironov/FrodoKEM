import PublicTransformHit
import PublicTransformTemplate
import PublicOpSlot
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
variable (x : Input) {d : ℕ}
    {s v h y : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "Z" => missing x.p
local notation "S" i:max => WideRead.span x.p (x.w i) (x.q i) (Expr.K x i)

/-! Address a detector leaf by dividing the slot number by the public
capacity. Only the challenge payload selects the fixed formula template.
Both the user and the scratch addresses remain runtime counters. -/
def pin (p : Profile) (w user : ℕ) : Tap p → ℕ
  | .inl i => (Shadow.address p 0 i).val
  | .inr j => Shadow.raw p w + (j.val + Readout.PackedDetector.F p*user)

def pos (p : Profile) (u w : ℕ) : Shadow.Pins p u w → ℕ
  | .inl i => i.val
  | .inr j => Shadow.raw p w + j.val

theorem input_eq (i : Fin u) : pos p u w ∘ input i = pin p w i.val := by
  funext a
  cases a <;> rfl

def pinRead (user : Counter In d v) (a : Tap x.p) :
    Counter In d (fun i z r => pin x.p (S i) (v i z r) a) := by
  cases a with
  | inl i => exact Counter.const (Shadow.address x.p 0 i).val
  | inr j =>
    exact ((Address.number x d Address.first).add
      ((Counter.const j.val).add ((Counter.const (Readout.PackedDetector.F x.p)).mul user))).congr
      (by intro i z r _; rw [Address.first_eq]; rfl)

variable [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]
open Joint.Switch.Focus (challengeAt index0_val)

def oneRow (idx : Counter In d v) (base : Counter In d s) :
    Indexed In d Z (fun i z r => code x.p (pin x.p (S i) (v i z r / x.c i))
      (shape (Selector.slotVal z (v i z r))) (s i z r+v i z r*stride x.p)) :=
  let cap := Address.number x d Expr.c
  let user := idx.div cap
  let data := challengeAt user ⟨x.users,x.caps⟩ (idx.mod cap)
  Indexed.select data (arms:=fun a i z r => code x.p (pin x.p (S i) (v i z r / x.c i))
      (shape a) (s i z r+v i z r*stride x.p))
    (fun a => codeRead x (src:=fun i z r => pin x.p (S i) (v i z r / x.c i)) (pinRead x user)
      (shape a) (base.add (idx.mul (Counter.const (stride x.p)))))

theorem one_eq [NeZero u] [NeZero c] (z : Packet p u c) (a : Readout.Slot u c) (base : ℕ) :
    code p (pin p w (Rank.position a / c)) (shape (Selector.slotVal z (Rank.position a))) base =
      code p (pos p u w) (Shadow.totalHit z a) base := by
  rw [← shape_eq,rename_code,input_eq]
  obtain ⟨h₁,h₂⟩ := split_rank a.1 a.2
  simp only [Fintype.card_fin, Rank.position_fin] at h₁ h₂
  unfold Selector.slotVal
  rw [h₁,h₂,index0_val,index0_val]

private theorem getFin (f : Fin n → I) (j : Fin (List.ofFn f).length) :
    (List.ofFn f)[j] = f ⟨j.val,by simpa using j.isLt⟩ := by
  change (List.ofFn f)[j.val] = _;rw [List.getElem_ofFn]

def prefixRead (base : Counter In d s) :
    Indexed In d Z (fun i z r => prefixRows x.p (pos x.p (x.u i) (S i)) (Shadow.totalHit z)
      (stride x.p) (s i z r) (Readout.slots (x.u i) (x.c i))) :=
  let m : Counter In d (fun i _ _ => Fintype.card (Readout.Slot (x.u i) (x.c i))) :=
    (Address.number x d (Expr.u*Expr.c)).congr (by
      intros;rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];rfl)
  (Indexed.loop m (oneRow x (Counter.reg ⟨1,by omega⟩) (base.weakenBy 2))).congr (by
    intro i z r _
    rw [Readout.slots,Joint.Switch.Focus.Guard.slot_order,Rank.ordered]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp
    intro j h₁ h₂
    simp only [List.getElem_ofFn,getFin]
    simp only [List.length_ofFn] at h₁
    let a := Rank.enum (Readout.Slot (x.u i) (x.c i)) ⟨j,h₁⟩
    have he := one_eq (w:=S i) z a (s i z r+j*stride x.p)
    rw [show Rank.position a = j from Rank.position_enum _] at he
    exact he)

def totalRead (base : Counter In d s) :
    Indexed In d Z (fun i z r => code x.p (pos x.p (x.u i) (S i)) (Shadow.total z (S i))
      (s i z r)) :=
  ((prefixRead x base).append (suffixRead x (Address.number x d (Expr.u*Expr.c))
    (stride x.p) base)).congr (by
      intro i z r _
      rw [Shadow.total,walk _ _ _ _ (hitSize z),Readout.slot_count]
      rfl)

def completeRead (base : Counter In d s) (dst : Counter In d v) :
    Indexed In d Z (fun i z r => finish x.p (pos x.p (x.u i) (S i)) (Shadow.total z (S i))
      (s i z r) (v i z r)) :=
  let read := totalRead x base
  let last := base.add ((Address.number x d Expr.total).sub (Counter.const 1))
  ((read.append (cxRead x last dst)).append (read.reverse.retag reverseTag rfl)).congr (by
    intro i z r _
    unfold finish Readout.Bennett.Formula.last
    rw [Shadow.total_nodes]
    rfl)
end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
