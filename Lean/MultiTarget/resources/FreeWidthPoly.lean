import FreeWidth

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
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
variable {P : ℕ → Profile} {W U C Q K L : ℕ → ℕ}
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (hk : Poly K) (hl : Poly L)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)

include hw hu hq hk hl hn hd hs hf hz in
theorem board_poly :
    Poly (fun i => boardBits (P i) (W i) (U i) (Q i) (K i) (L i)) ∧
    Poly (fun i => jointBits (P i) (W i) (U i) (Q i) (K i) (L i)) := by
  obtain ⟨hp,latch,_,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have row : Poly (fun i => rowBits (P i)) :=
    (((Poly.const 512).mul hn).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (P i)).le)
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  have frame : Poly (fun i => Source.frameWidth (P i)) := by
    simp only [Pulse.Payload.frame_bits]
    exact hp.add hs
  have mem := WidePort.Sparse.wires_poly hs hf hz row addr hw hq hk
  have payload := Pulse.Payload.width_poly frame latch he hf hw hu ((Poly.const 4).mul hq)
  have count := (two.mul (hq.add hq)).add two
  have aux := ((one.add (hs.add hs)).add row).add count
  have work := (hl.add one).add (hp.add (mem.add (hp.add three)))
  have hardware := aux.add ((one.add he).add (payload.add (row.add work)))
  have board : Poly (fun i => boardBits (P i) (W i) (U i) (Q i) (K i) (L i)) :=
    ((hu.mul hf).add (three.mul (addr.add hf))).add hardware
  exact ⟨board, (count.of_le (fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)).add board⟩

local notation "need" => (fun i => SynthField.need (P i) (W i))
local notation "tail" => (fun i => WideRead.Board.reserve (P i) (W i) (U i) (C i) (Q i))

include hw hu hc hq hn hd hs hf hz in
theorem board_polynomial :
    Poly (fun i => boardBits (P i) (W i) (U i) (Q i) (need i) (tail i)) ∧
    Poly (fun i => jointBits (P i) (W i) (U i) (Q i) (need i) (tail i)) := by
  obtain ⟨hp,latch,reply,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have one := Poly.const 1
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add he))).add hf)
  have hK : Poly need := by
    simp only [SynthField.need,BitRecord.aux_eq]
    exact ((Poly.const 12).mul hE).add (Poly.const 12)
  have row : Poly (fun i => rowBits (P i)) :=
    (((Poly.const 512).mul hn).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (P i)).le)
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  have hL : Poly tail := by
    refine (Coherent.Synth.allocation_poly hu hc hw hq hK (Poly.const 0)
      hf hs hz row addr latch reply he).of_le ?_
    intro i
    simp only [Coherent.Synth.allocation,WidePort.Sparse.spaceBound]
    omega
  exact board_poly hw hu hq hK hL hn hd hs hf hz

end
end Frodo.Security.SeedOnly.UniformGate.Free
