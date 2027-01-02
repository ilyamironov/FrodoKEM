import FreeFinishRun
import FreeHeld
import FreeScript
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
open Wide.Common.Direct
open QuantumDecapInstrument.Sequence

def grow : Shared.Circuit p S :=
  Coherent.Synth.route w q k l le (Finish.empty p) expands (expandStep p w d)

def freeFront : Program p (Port p × Port p × Port p × S) :=
  .seq (.seq (.block ((((grow w q k l le).reserve (Port p)).reserve (Port p)).reserve (Port p)))
    (((held p w u q k l).reserve (Port p)).reserve (Port p)))
    (Finish.program cx w q k l le z ok hk)

variable (coin : Coins p t) (h : Tape p) (T : Table p)

theorem grow_ok :
    Along (fun x => (clear p,clear p,clear p,x))
      ((Coherent.Synth.route (u:=u) w q k l le coin expands (expandStep p w d)).run T)
      (((((grow (p:=p) (u:=u) w q k l le).reserve (Port p)).reserve (Port p)).reserve (Port p)).run T) := by
  have e : (Coherent.Synth.route (u:=u) w q k l le coin expands (expandStep p w d)).run T =
      (grow (u:=u) w q k l le).run T := by
    simp only [grow,Coherent.Synth.route,Shared.Circuit.Predicate.control_run,
      execute_expand_free w q k l le coin (Finish.empty p)]
  rw [e]
  exact chain (chain (spectator (clear p) _ T) (spectator (clear p) _ T))
    (spectator (clear p) _ T)

theorem freeFront_ok (ha : WidePort.answer coin = WidePort.specification h) :
    Along (fun x => (clear p,clear p,clear p,x))
      ((Coherent.Synth.runFront cx w q k l le coin z ok hk).run T)
      (Assembly.gate h T (freeFront cx w q k l le z ok hk)) := by
  have hold := chain (chain (held_ok p w u q k l le coin h T ha)
    (extra_ok _ (clear p) h T)) (extra_ok _ (clear p) h T)
  exact ((grow_ok (u:=u) w q k l le coin T).then_gate hold).then_gate
    (Finish.program_ok cx w q k l le z ok hk coin h T ha)

theorem freeFront_calls : (freeFront cx w q k l le z ok hk).calls = 10 := by
  simp only [freeFront,Program.calls,Program.reserve_calls,Finish.program,read3_calls]
  erw [held_calls p w u q k l]

end
end Frodo.Security.SeedOnly.UniformGate.Free
