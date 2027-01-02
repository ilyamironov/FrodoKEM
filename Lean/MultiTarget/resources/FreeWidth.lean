import FreeScan
import SynthSize
import CoherentPayloadProfile

/-! Logical storage of the private-port board. One digest per user and
three reusable private ports suffice in addition to the scan register.
The interpolation witness has no place in this layout. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Coherent.Synth (product bits_size word_size)
open FreeDetect (Port)
open Figure5LimitedEncoding (bits)
open BitSparse.Packed (reserveSize)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

def hardwareBits (p : Profile) (w u q k l : ℕ) :=
  let seed := 8*p.seedSEBytes
  let field := 8*p.secBytes
  let memory := WidePort.Sparse.wires seed field (8*p.saltBytes) (rowBits p) (bits p) w q k
  let payload := Pulse.Payload.width (Source.frameWidth p) (Source.latchWidth p)
    (addressWidth p) field w u (4*q)
  (keyBits p + rowBits p + (2*(q+q)+2)) +
    ((1+addressWidth p) + (payload + (rowBits p +
      ((l+1) + (portWidth p + (memory + (portWidth p+3)))))))

def boardBits (p : Profile) (w u q k l : ℕ) :=
  u*(8*p.secBytes) + 3*(bits p + 8*p.secBytes) + hardwareBits p w u q k l

def jointBits (p : Profile) (w u q k l : ℕ) :=
  Nat.clog 2 (2*(q+q)+2) + boardBits p w u q k l

theorem bank_width (p : Profile) (u : ℕ) :
    Storage.bits (Bank p u) ≤ u*(8*p.secBytes) := by
  apply Nat.clog_le_of_le_pow
  simp only [Bank,SynthField.Response.Buf,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [Nat.mul_comm 8,pow_mul' 2 u (p.secBytes*8)]

theorem port_width (p : Profile) : Storage.bits (Port p) ≤ bits p + 8*p.secBytes := by
  rw [Nat.mul_comm 8]
  exact product ((Storage.encoding _ _).mp ⟨privateAddr p⟩) (bits_size _)

theorem hardware_width (p : Profile) (w u q k l : ℕ) :
    Storage.bits (Coherent.Synth.Hardware p w u q k l) ≤ hardwareBits p w u q k l := by
  let m := 2*(q+q)+2
  let n := BitSparse.width p w q (reserveSize p w q k)+1
  let J := Coherent.Space p w q k l
  have aux : Storage.bits (SynthScan.Scratch p m) ≤ keyBits p + rowBits p + m :=
    product (product ((Storage.encoding _ _).mp ⟨publicAddr p⟩) (bits_size _)) (bits_size _)
  have address : Storage.bits (Val (addressWidth p) → Bool) ≤ 1+addressWidth p := by
    simpa [Val] using word_size (Val (addressWidth p))
  have work : Storage.bits J ≤ (l+1) + (portWidth p + (Wide.span p n+1)) :=
    product (bits_size _) (UniformGate.width p _)
  have wire : portWidth p + n = WidePort.Sparse.wires (8*p.seedSEBytes) (8*p.secBytes)
      (8*p.saltBytes) (rowBits p) (bits p) w q k := by
    unfold WidePort.Sparse.wires
    rw [← WidePort.Sparse.spare_bits p w k]
    exact BitSparse.Packed.exact_space p w q (BitSparse.Packed.spare p w k)
  unfold Wide.span at work
  conv_rhs at work => rw [wire,Nat.add_assoc _ (portWidth p+2) 1]
  have payload := (word_size (Coherent.Pins.Code p w u q)).trans_eq (Pulse.Payload.pin_count p w u (4*q))
  exact product aux (product address (product payload (product (bits_size _) work)))

theorem board_width (p : Profile) (w u q k l : ℕ) :
    Storage.bits ((Bank p u × Port p × Port p) × Port p × Coherent.Synth.Hardware p w u q k l) ≤
      boardBits p w u q k l := by
  have a := port_width p
  exact (product (product (bank_width p u) (product a a)) (product a (hardware_width p w u q k l))).trans_eq
    (by unfold boardBits; ring)

theorem joint_width (p : Profile) (w u q k l : ℕ) :
    Storage.bits (Assembly.Joint (q+q)
      ((Bank p u × Port p × Port p) × Port p × Coherent.Synth.Hardware p w u q k l)) ≤
      jointBits p w u q k l :=
  (Assembly.joint_bits _ _).trans (Nat.add_le_add_left (board_width p w u q k l) _)

end
end Frodo.Security.SeedOnly.UniformGate.Free
