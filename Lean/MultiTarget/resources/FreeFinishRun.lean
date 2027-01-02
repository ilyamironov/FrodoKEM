import FreeFinish
import FreeCascade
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
set_option maxHeartbeats 850000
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
open Shared.Circuit.Predicate (bundle)
open BitSparse.Packed (reserveSize)
local notation "N" => BitSparse.width p w q (reserveSize p w q k)+1
local notation "bus" => WidePort.hashPins p N (Wide.extra p)
local notation "O" => Pulse.Output p w u

theorem localWord (r : Buf p) (o : O) (s t : State J) (i : J)
    (eq : ∀ y, (∀ b, third w q k l z b o y = third w q k l z b o i) → t y = s y) :
    applyWord cx w q k l le z ok hk r o t i = applyWord cx w q k l le z ok hk r o s i := by
  have general (const : ∀ y b, third w q k l z b o y = third w q k l z b o i) :
      applyWord cx w q k l le z ok hk r o t i = applyWord cx w q k l le z ok hk r o s i := by
    rw [show t = s by ext y; exact eq y (const y)]
  rcases o with _|⟨op,j⟩
  · exact general (by intros; rfl)
  cases op with
  | digest =>
    let f := fun x v => Coherent.Synth.enable p false x && r v
    exact eq (i.1,i.2.1,(bus).update f i.2.2) (fun _ => (bus).stable f i.2.2)
  | lanePost =>
    let f := fun x v => Coherent.Synth.enable p true x && r v
    exact eq (i.1,i.2.1,(bus).update f i.2.2) (fun _ => (bus).stable f i.2.2)
  | _ => exact general (by intros; rfl)

def action (r : Buf p) : Unitary S :=
  bundle (rowBits p) (fun v : F => applyWord cx w q k l le z ok hk r (dec v))

def program : Program p (Port p × Port p × Port p × S) :=
  read3 (fun x : S => first w z (dec x.1)) (fun r x => second w r (dec x.1))
    (fun _ b x => third w q k l z b (dec x.1) x.2.2) (action cx w q k l le z ok hk)

theorem program_ok (coin : Coins p t) (h : Tape p) (T : Table p)
    (ha : WidePort.answer coin = WidePort.specification h) :
    Along (fun x => (clear p,clear p,clear p,x))
      (bundle (rowBits p) (fun v : F => Coherent.Synth.finish cx w q k l le coin z ok hk (dec v)))
      (Assembly.gate h T (program cx w q k l le z ok hk)) := by
  refine read3_ok _ _ _ _ h T _ ?_ ?_
  · intro ψ x
    exact resolve cx w q k l le z ok hk coin h ha (dec x.1)
      (WithLp.toLp 2 fun i => ψ (x.1,x.2.1,i)) x.2.2
  · intro r s t x eq
    exact localWord cx w q k l le z ok hk r (dec x.1)
      (WithLp.toLp 2 fun i => s (x.1,x.2.1,i))
      (WithLp.toLp 2 fun i => t (x.1,x.2.1,i)) x.2.2
      (fun y hy => eq (x.1,x.2.1,y) rfl (fun _ => rfl) (fun _ b => hy b))

end Finish
end
end Frodo.Security.SeedOnly.UniformGate.Free
