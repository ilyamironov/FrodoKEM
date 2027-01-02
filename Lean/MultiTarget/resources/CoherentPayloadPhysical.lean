import CoherentPayloadNumbers
import CoherentPayloadProfile
import CoherentReplayDevice

/-! Cost of writing the control word and erasing it afterwards.
The wire budget includes the actual history and the output word. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}


open PrivateCoins Assembly MatrixOracle QuantumChallengeCell RewindAmplify Wire Routed
open Structural.Control StructPort.Route

variable {q : ℕ} [NeZero u]

theorem physical640 (g : KEM.Generator) (d : Public (Shadow.standard .l640 g) u c)
    (e : Physical.Entry (Shadow.standard .l640 g) w) (n : ℕ) (A : Pass) (i : ℕ)
    (ops : List (Opcode (Shadow.standard .l640 g))) (fit : ops.length ≤ q) (tariff : ℕ) :
    let gs := gates d e n (4*q) A i ops (placement d e n (4*q) A i ops)
    let z := bill640 w u c q
    let y := payload640 w u q
    blockPhysical tariff gs + blockPhysical tariff (daggerBlock gs) ≤
      2*(156*(q+1)*z + 234*y + 1) ∧
    wiresNeeded d e n (4*q) A i ops ≤ n*(408519+w) +
      (y + ((q+1)*(3*z+2+cells640 w u c q) + 9*y + 2)) := by
  intro gs z y
  have h := both_cost d e n (4*q) A i ops (placement ..) fit tariff
  have s := workspace d e n (4*q) A i ops fit
  obtain ⟨_,ht,hs⟩ := bound640 g w u c q
  have he : Physical.entryWidth (Shadow.standard .l640 g) w = 408519+w := by
    have hp : portWidth (Shadow.standard .l640 g) = 407619 :=
      congrArg (fun v => v.2.2.1) (Shadow.frodo640 g)
    unfold Physical.entryWidth
    rw [Pulse.Payload.frame_bits,hp,
      show (Shadow.standard .l640 g).seedSEBytes = 32 by rfl,
      show addressWidth (Shadow.standard .l640 g) = 512 by rfl,
      show (Shadow.standard .l640 g).secBytes = 16 by rfl]
    omega
  rw [ht] at h
  rw [hs,he,(dimensions640 g w u c q).1] at s
  exact ⟨h,s⟩

theorem physical_poly {P : ℕ → Profile} {W U C Q N : ℕ → ℕ} [∀ i, NeZero (U i)]
    (d : ∀ i, Public (P i) (U i) (C i)) (e : ∀ i, Physical.Entry (P i) (W i))
    (A : ℕ → Pass) (j : ℕ → ℕ) (ops : ∀ i, List (Opcode (P i)))
    (fit : ∀ i, (ops i).length ≤ Q i) (tariff : ℕ → ℕ)
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (hN : Poly N)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes)
    (hf : Poly fun i => 8*(P i).secBytes) (hz : Poly fun i => 8*(P i).saltBytes) :
    Poly (fun i =>
      let gs := gates (d i) (e i) (N i) (4*Q i) (A i) (j i) (ops i) (placement ..)
      blockPhysical (tariff i) gs + blockPhysical (tariff i) (daggerBlock gs)) ∧
    Poly (fun i => wiresNeeded (d i) (e i) (N i) (4*Q i) (A i) (j i) (ops i)) := by
  obtain ⟨ht,hz'⟩ := full_sweep_poly hw hu hc hq hn hd hs hf hz
  obtain ⟨hp,hl,hr,ha⟩ := profile_lengths hn hd hs hf hz
  have hy := (lengths_poly hw hu hc ((Poly.const 4).mul hq) hq hp hs hf hl hr ha).1
  have one := Poly.const 1
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add ha))).add hf)
  refine ⟨((Poly.const 2).mul (ht.add one)).of_le ?_,((hN.mul hE).add (hy.add hz')).of_le ?_⟩
  · intro i
    exact both_cost _ _ _ _ _ _ _ _ (fit i) _
  · intro i
    exact workspace _ _ _ _ _ _ _ (fit i)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
