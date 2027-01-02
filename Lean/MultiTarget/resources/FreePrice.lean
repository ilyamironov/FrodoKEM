import FreeBody
import FreeScanPrice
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
open Wide.Common.Direct (expandStep)
open WidePort.Sparse
local notation "gr" => grow (p:=p) (u:=u) w q k l le
local notation "heldLen" => List.length (Held.middle p w q k)
local notation "moves" => Held.moves q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)

theorem grow_queries : (gr).queries = 2 := by
  rw [grow,route_queries]
  rfl

theorem freeBody_price (v x y : ℕ) :
    (freeBody cx w q k l le z ok hk).weighted v x y =
      (4*u+10)*v + (16*q+10)*x + ((gr).locals + (6*M+5) + heldLen + 2*u+6)*y := by
  rw [freeBody,Program.weighted,prefixGate,FreeDetect.move_price,suffixGate,FreeDetect.move_price]
  simp only [Program.weighted_reserve,freeFront]
  change ((((((gr).reserve (Port p)).reserve (Port p)).reserve (Port p)).charge x y +
    (((held p w u q k l).reserve (Port p)).reserve (Port p)).weighted v x y) +
    (Finish.program cx w q k l le z ok hk).weighted v x y) + _ = _
  erw [freeScan_price,Shared.Circuit.reserve_charge,Shared.Circuit.reserve_charge,Shared.Circuit.reserve_charge,
    Program.weighted_reserve,Program.weighted_reserve,held_price,Finish.program,read3_price,
    Shared.Circuit.price,grow_queries,Shared.classicalWork]
  ring

theorem freeBody_queries (h : Tape p) :
    ((freeBody cx w q k l le z ok hk).lower h).queries = 16*q+10 := by
  rw [Shared.Circuit.queries,Program.weighted_lower,freeBody_price]
  ring

theorem freeBody_limit (v x y : ℕ) :
    (freeBody cx w q k l le z ok hk).weighted v x y ≤
      (4*u+10)*v + (16*q+10)*x + (blocks p w q + moves + 2*u+6)*y := by
  rw [freeBody_price]
  have bound := circuit_count cx w q k l le (Finish.empty p) z ok hk (fun _ _ => false)
  let f := Coherent.Synth.runFront cx w q k l le (Finish.empty p) z ok hk
  change 1+(((f.reserve D).reserve (SynthScan.Scratch p M)).locals +
    (Coherent.Synth.scan cx w q k l le (Finish.empty p) z hk).locals + 1) ≤ _ at bound
  rw [Shared.Circuit.reserve_locals,Shared.Circuit.reserve_locals,scan_count] at bound
  have front : (gr).locals ≤ f.locals := by
    change (gr).locals ≤ (gr).locals +
      (Coherent.Synth.route (u:=u) w q k l le (Finish.empty p) reads (request w)).locals + 1
    omega
  have lim : heldLen ≤ moves := Held.middle_cost p w q k
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Free
