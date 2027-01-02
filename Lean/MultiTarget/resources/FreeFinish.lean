import FreeBank
import FreeLocal
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open Coherent Coherent.Synth
open SynthField.Response (Addr Buf)
open FreeDetect (Port clear)
variable {u c d t : ℕ} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c]
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q)
    (z : Packet p u c) (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k)
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "S" => Coherent.Synth.Stack p w u q k l
local notation "P" => Coherent.Synth.Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)

namespace Finish
open SynthField.Response
open BitSparse.Packed (reserveSize)
open QuantumDecapInstrument.Sequence
open Wide.Common.Direct (execute)
local notation "N" => BitSparse.width p w q (reserveSize p w q k)+1
local notation "bus" => WidePort.hashPins p N (Wide.extra p)
local notation "O" => Pulse.Output p w u

def first : O → SynthField.Response.Addr p
  | some (.response i _ _,_) => digestAddress z i
  | _ => fun _ => false

def second (r : Buf p) : O → SynthField.Response.Addr p
  | some (.response _ ct x,_) => preAddress r ct x
  | _ => fun _ => false

def busAddr (i : J) : SynthField.Response.Addr p := fun v => i.2.2 ((bus).addr v)

def third (r : Buf p) (o : O) (i : J) : SynthField.Response.Addr p :=
  match o with
  | some (.response j ct x,_) =>
    finalAddress ct (SynthField.Response.choose x.isSome r
      (SynthField.Response.fetch (fun j => privateCode p (z.1.fallback j)) j))
  | some (.digest,_) | some (.lanePost,_) => busAddr w q k l i
  | _ => fun _ => false

def raw (h : Tape p) (x : SynthField.Response.Addr p) := privateCode p (h (FreeDetect.decode p x))

theorem raw_eq (h : Tape p) (a : Figure5QuantumCPA.Addr p) :
    raw h (privateAddr p a) = privateCode p (h a) := by
  rw [raw,FreeDetect.decode,(privateAddr p).injective.extend_apply]
  rfl

def maskOp (last : Bool) (r : Buf p) : Unitary J :=
  act fun _ => (bus).gate (fun x i => enable p last x && r i) p

/-- The syntactic non-query operations are specialized at a zero-length
coefficient vector. They are independent of that choice on the whole space. -/
def empty (p : Profile) : Coins p 0 := fun i => Fin.elim0 i

def applyWord (r : Buf p) (o : O) : Unitary J :=
  match o with
  | some (.response ..,_) =>
    ((SynthField.endpointPlan p w q k hk ((BitRecord.Reply.bitsOf p).symm r)).circuit l).run
      (Coherent.Synth.dummy p)
  | some (.digest,_) => maskOp w q k l false r
  | some (.lanePost,_) => maskOp w q k l true r
  | _ => Coherent.Synth.finish cx w q k l le (empty p) z ok hk o

variable (coin : Coins p t) (h : Tape p) (ha : WidePort.answer coin = WidePort.specification h)

include ha in
theorem resolved (i : Fin u) (ct : Source.Cipher p) (x : Option (Derive p)) :
    let r := raw h (digestAddress z i)
    let s := raw h (preAddress r ct x)
    WidePort.specification h (finalAddress ct (SynthField.Response.choose x.isSome s
      (SynthField.Response.fetch (fun j => privateCode p (z.1.fallback j)) i))) = SynthField.Response.result z coin i ct x := by
  dsimp only [SynthField.Response.result,SynthField.Response.last,SynthField.Response.pre,digestAddress]
  have valid (a : Figure5QuantumCPA.Addr p) : WidePort.specification h (privateAddr p a) = privateCode p (h a) := by
    rw [WidePort.specification,(privateAddr p).injective.extend_apply]; rfl
  rw [ha,fetched,raw_eq,pre_eq,raw_eq,valid,pre_eq,valid]

theorem update_at {n : ℕ} (b : WidePort.Bus p n) (x : Bits n)
    (f g : SynthField.Response.Addr p → Buf p) (agree : f (x ∘ b.addr) = g (x ∘ b.addr)) :
    b.update f x = b.update g x := by
  unfold WidePort.Bundle.update
  rw [agree]

include ha in
theorem masked (last : Bool) (ψ : State J) (i : J) :
    hashGate w q k l coin last ψ i =
      maskOp w q k l last (WidePort.specification h (busAddr w q k l i)) ψ i := by
  obtain ⟨r,t⟩ := i
  rw [← ha]
  have eq := update_at (bus) t.2 (Coherent.Synth.gated coin last)
    (fun x j => enable p last x && WidePort.answer coin (busAddr w q k l (r,t)) j) (by rfl)
  exact congrArg (fun b => ψ (r,t.1,b)) eq

include ha in
theorem resolve (o : O) (ψ : State J) (i : J) :
    let r := raw h (first w z o)
    let s := raw h (second w r o)
    Coherent.Synth.finish cx w q k l le coin z ok hk o ψ i =
      applyWord cx w q k l le z ok hk (WidePort.specification h (third w q k l z s o i)) o ψ i := by
  intro r s
  rcases o with _|⟨op,j⟩
  · rfl
  cases op with
  | response b ct x =>
    have eq := resolved z coin h ha b ct x
    dsimp only at eq
    unfold s r
    simp only [first,second,third,eq]
    rfl
  | gate g =>
    exact congrArg (fun v : Shared.Circuit p J => v.run (Coherent.Synth.dummy p) ψ i)
      (Wide.Common.Direct.execute_gate_free w q k l le coin (empty p) g)
  | observe a =>
    exact congrArg (fun v : Shared.Circuit p J => v.run (Coherent.Synth.dummy p) ψ i)
      (Wide.Common.Direct.execute_observe_free w q k l le coin (empty p) j a)
  | lanePost => exact masked w q k l coin h ha true ψ i
  | digest => exact masked w q k l coin h ha false ψ i
  | _ => rfl

end Finish
end
end Frodo.Security.SeedOnly.UniformGate.Free
