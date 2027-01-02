import PublicGenSelector
import ReaderRanked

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

/-! Concrete reader for the final layer of every padded selector. The
absent command is the first one-hot opcode with all other bits unset.
The register offset includes the entire replay cell and time bank. -/
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Pulse (Time)
open Source.Adaptive.Readout.Pulse.Payload (Pin)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit register_size)
open Source.Adaptive.Readout.Packed.Tick (cardTime cardPayload)
open Formula (Item)

private theorem absent {p : Profile} {w u b : ℕ} (j : Pin p w u b) :
    Source.Adaptive.Readout.Pulse.Payload.encode b none j = decide (Rank.position j < 1) := by
  rcases j with j|j|⟨j,k⟩|⟨j,k⟩|j|j|j|j
  · change decide (j = (0 : Fin 20)) = decide (j.val < 1)
    simp
  all_goals
    simp [Source.Adaptive.Readout.Pulse.Payload.encode,
      Source.Adaptive.Readout.Pulse.Payload.parts,Source.Adaptive.Readout.Pulse.Payload.timeBit,
      Rank.position_inr,Fintype.card_fin]

def zeroReg : Expr :=
  1+(Expr.compact+((2*0+2)*Expr.tag+((0+1)+(1+(Expr.u*Expr.c+(Expr.u*Expr.c+Expr.answer))))))
def targetSize : Expr := 2*Expr.q*Expr.entry
def scratchStart := targetSize+Expr.payload

variable (x : Input)
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
local notation "J" i => Pin x.p (x.w i) (x.u i) (4*x.q i)

def extractItem {d : ℕ} {s : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (src : Counter In (d+2) s) : Item In (d+2) Z :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let test := (Read.lt idx (Counter.const 1)).map (fun b (v _ _ : Bool) => v ^^ b)
  let off := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d+2) false)
  let pin := src.add ((Address.number x (d+2) zeroReg).add
    ((Address.number x (d+2) Expr.clock).add idx))
  Item.lut G test (Item.leaf G pin) off off

def extractReader (d : ℕ) : Formula.Batch.Reader G In d Z (fun i _ _ =>
    finish x.p (x.w i) (x.u i) (x.c i) (x.q i)) := by
  refine Formula.Batch.ranged ((Address.number x d Expr.payload).congr ?_) ?_
    (fun src => extractItem x src) ?_
  · intro i z r _
    exact (cardPayload x.p (x.w i) (x.u i) (4*x.q i)).symm
  · intro i _ _ t j
    exact congrArg (t+·) (Rank.position_enum (A:=J i) j)
  · intro s src i z r _ j hj
    let b := Rank.enum (J i) j
    have e : atReg 1 r = Rank.position b := hj.trans (Rank.position_enum (A:=J i) j).symm
    change Formula.lut G (fun a _ _ => a ^^ decide (atReg 1 r < 1))
      (Formula.leaf G (s i z r+(zeroReg.eval x i+(Expr.clock.eval x i+atReg 1 r))))
      (Formula.bit G false) (Formula.bit G false) =
        plan x.p (Device.consecutive (s i z r))
          (Source.Adaptive.Readout.Packed.Tick.extract (c:=x.c i) b)
    rw [e,← absent,show zeroReg.eval x i = Fintype.card (WireBit x.p (x.w i) (x.u i) (x.c i) 0)
      from (register_size ..).symm,show Expr.clock.eval x i = Fintype.card (Time (4*x.q i))
        from (cardTime _).symm]
    rfl

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
