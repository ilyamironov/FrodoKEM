import Wide640

/-! The lower bound holds at any halting time, even if the chosen
clock is loose. It follows from the number of actual emitted bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

open MatrixOracle.Detect
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (ins literal)
open Routed (ScriptAt)

namespace Lower
open Demand.Binary

theorem written (i : ℕ) (A : Oracle p) (z : PublicData p (U i) (C i)) (h : Tape p) :
    stride p * (2*BitContract.privateCount p) ≤
      10*((binary a sz).raw i A z).length + stride p*7 := by
  let m := binary a sz
  let xs := m.words i (m.packet i A z)
  have actual : m.build i A z = parse (width a sz i) xs := by
    rw [Streamed.Target.build,(m.generated i A z).1]
    rfl
  have eq : ((parse (width a sz i) xs).compile (probes a i)).program.calls =
      2*BitContract.privateCount p := by
    rw [← actual]
    have e : m.build i A = parseAt a sz i A :=
      (Streamed.Target.convert_build (monitor a sz) i A).trans
        (funext (fun x => (generates a sz i A x).2))
    rw [e]
    exact (counts a sz i A z h).2.2
  have bound : 2*BitContract.privateCount p ≤ pass xs.length := by
    rw [← eq,Program.weighted_calls]
    exact (Program.weighted_le _ le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans (pass_bound _ _ _)
  have le := Nat.mul_le_mul_left (stride p) bound
  rw [pass,Nat.mul_add,Nat.mul_left_comm _ 10, Nat.mul_comm (stride p) xs.length] at le
  rw [Streamed.Target.raw_eq,encoded_size]
  exact le

private theorem numeric (x y t : ℕ) (n : ℕ)
    (h : 815261 * (2*(x + (y + 2^(n+5)))) ≤ 10*t + 815261*7) :
    2^(n+5+17) < t := by
  rw [pow_add] at h
  rw [pow_add,pow_add]
  have pos : 0 < 2^n := pow_pos (by decide) _
  norm_num at h ⊢
  omega

variable (gen : KEM.Generator)
variable {U W C : ℕ → ℕ} (a : Source.Family (Shadow.standard .l640 gen) U W) (sz : Sizes U C)
  [LinearOrder (Derive (Shadow.standard .l640 gen))] [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

theorem bits640 (i : ℕ) (A : Oracle (Shadow.standard .l640 gen))
    (z : Wire.PublicData (Shadow.standard .l640 gen) (U i) (C i))
    (h : PrivateCoins.Tape (Shadow.standard .l640 gen)) :
    2^78161 < ((binary a sz).raw i A z).length := by
  have floor := written a sz i A z h
  have e : portWidth (Shadow.standard .l640 gen) = 407619 := congrArg (fun x => x.2.2.1) (Shadow.frodo640 gen)
  rw [Demand.Binary.stride,e,BitContract.privateCount,BitContract.privateRows] at floor
  let p := Shadow.standard .l640 gen
  have hn : p.n = 640 := rfl
  have hd : p.d = 15 := rfl
  have hf : p.secBytes = 16 := rfl
  have hs : p.saltBytes = 32 := rfl
  have key : 128 + 8*p.n*p.d = 76928 := by rw [hn,hd]
  have deriv : 8*p.secBytes + (8*p.secBytes + 8*p.saltBytes) = 512 := by rw [hf,hs]
  have body : (8*p.n+64)*p.d + (8*p.saltBytes + 8*p.secBytes) = 78139+5 := by
    rw [hn,hd,hf,hs]
  rw [key,deriv,body,show 23+2*407619 = 815261 by decide] at floor
  rw [show 78161 = 78139+5+17 by decide]
  exact numeric (2^76928) (2^512) ((binary a sz).raw i A z).length 78139 floor


theorem halt640 (i : ℕ) (A : Oracle (Shadow.standard .l640 gen))
    (z : Wire.PublicData (Shadow.standard .l640 gen) (U i) (C i))
    (h : PrivateCoins.Tape (Shadow.standard .l640 gen)) (t : ℕ) :
    let b := binary a sz
    let state := b.output.machine.run i (serial b.readCache (b.packet i A z)) t
    state.state = none → 2^78161 < t ∧ 2^78161 < state.space := by
  intro b state done
  let input := serial b.readCache (b.packet i A z)
  have emits : b.output.machine.emits i input t state.output := ⟨done,rfl⟩
  have eq : state.output = b.raw i A z := b.output.machine.unique emits (b.halted i A z 0)
  have big : 2^78161 < state.output.length := eq.symm ▸ bits640 gen a sz i A z h
  refine ⟨big.trans_le (b.output.machine.emitted_length emits),big.trans_le ?_⟩
  rw [Config.output,List.length_reverse,Config.space]
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

end Lower
end
end Frodo.Security.SeedOnly.UniformGate.Wide
