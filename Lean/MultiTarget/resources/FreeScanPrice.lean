import FreeScan
import SynthLocal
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

theorem preload_price (I : Type) [Fintype I] (is : List (Fin u)) (v x y : ℕ) :
    (preload z I is).weighted v x y = is.length*(2*v+y)+y := by
  induction is with
  | nil => simp [preload,Program.weighted,Shared.Circuit.charge]
  | cons i is ih =>
    change v + (y + v) + (preload z I is).weighted v x y = _
    rw [ih,List.length_cons]
    ring

theorem freeScan_price (v x y : ℕ) :
    (freeScan cx w q k l le z hk).weighted v x y =
      4*u*v + 4*M*x + (6*M+5+2*u+2)*y := by
  let coin : Coins p 0 := fun i => Fin.elim0 i
  let b := preload z P (List.finRange u)
  let a := scanning cx w q k l le z hk
  change b.weighted v x y + ((a.join.reserve (Port p)).charge x y + b.weighted v x y) = _
  unfold a b
  rw [preload_price,List.length_finRange,Shared.Circuit.reserve_charge,
    Family.cost _ (digest z (PrivateCoins.eval coin)),branch_scan,Shared.Circuit.price,
    Coherent.Synth.scan_count,Coherent.Synth.scan_queries,Shared.classicalWork]
  ring

end
end Frodo.Security.SeedOnly.UniformGate.Free
