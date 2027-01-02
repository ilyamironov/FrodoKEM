import SynthReadResult
import SynthReaderBounds
import SynthScanCost
import SynthFieldBudget
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Figure5LimitedEncoding (bits)

variable {P : ℕ → Profile} {W U C Q N D R X Y : ℕ → ℕ} [∀ i, NeZero (U i)]
    (hN₀ : ∀ i, N i ≤ 2*Q i) (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (ht : Poly D) (hr : Poly R)
    (hx : Poly X) (hy : Poly Y)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)

local notation "K" => (fun i => SynthField.need (P i) (W i))
local notation "M" => (fun i => 2*(Q i+Q i)+2)

include hN₀ hw hu hc hq ht hr hx hy hn hd hs hf hz in
theorem polynomial :
    Poly (fun i => tariff (P i) (W i) (Q i) (R i) (X i) (Y i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (C i) (Q i) (K i) (D i)) ∧
    Poly (fun i => SynthReader.Bill.time (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i)) ∧
    Poly (fun i => SynthReader.Bill.tightTime (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i) (R i)) ∧
    Poly (fun i => SynthReader.Bill.space (P i) (W i) (U i) (C i) (Q i) (N i) (K i) (D i)) ∧
    Poly (fun i => SynthScan.probeTime (P i).n (P i).d (8*(P i).seedSEBytes)
      (8*(P i).secBytes) (8*(P i).saltBytes) (U i) (M i) (addressWidth (P i)) (X i) (Y i)) ∧
    Poly (fun i => SynthScan.space (P i).n (P i).d (8*(P i).seedSEBytes)
      (8*(P i).secBytes) (8*(P i).saltBytes) (U i) (M i) (addressWidth (P i))) ∧
    Poly (fun i => SynthField.Response.limit (U i) (8*(P i).secBytes) (bits (P i)) (D i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have hN := two.mul hq
  obtain ⟨hp,hl,hb,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add he))).add hf)
  have hk : Poly K := by
    simp only [SynthField.need,BitRecord.aux_eq]
    exact ((Poly.const 12).mul hE).add (Poly.const 12)
  have row : Poly (fun i => rowBits (P i)) :=
    (((Poly.const 512).mul hn).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (P i)).le)
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  have hM := (two.mul (hq.add hq)).add two
  obtain ⟨_,hwk⟩ := Packed.Tick.full_sweep_poly hw hu hc hq hn hd hs hf hz
  have hL := (Packed.Tick.lengths_poly hw hu hc ((Poly.const 4).mul hq) hq hp hs hf hl hb he).1
  have phys := (hN.mul hE).add (hL.add hwk)
  have alloc := allocation_poly hu hc hw hq hk ht hf hs hz row addr hl hb he
  have readers := SynthReader.Bill.varying hw hu hc hq (hN.of_le hN₀) hk ht hn hd hs hf hz
  exact ⟨tariff_poly hw hq hr hx hy hs hf hz row addr,(hp.add phys).add alloc,
    readers.1,SynthReader.Bill.tight_poly hr readers.1,readers.2,SynthScan.probe_polynomial hn hd hs hf hz hu hM he hx hy,
    (SynthScan.polynomial hn hd hs hf hz hu hM he hx hy).2,
    (SynthField.Response.polynomial hu hf addr ht alloc).1⟩

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
