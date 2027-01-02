import CoherentPayloadPoly
import BitContract

/-! Varying source and primitive dimensions. The only size hypotheses
for the profile are matrix dimension and coefficient, seed, output
and salt lengths. The register, public key and packed ciphertext
widths are derived from the arithmetic layout. -/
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



variable {P : ℕ → Profile} {W U C Q : ℕ → ℕ}
  (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q)
  (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
  (hs : Poly fun i => 8*(P i).seedSEBytes)
  (hf : Poly fun i => 8*(P i).secBytes)
  (hz : Poly fun i => 8*(P i).saltBytes)

include hn hd hs hf hz in
theorem profile_lengths :
    Poly (fun i => portWidth (P i)) ∧
    Poly (fun i => latchWidth (P i)) ∧
    Poly (fun i => replyWidth (P i)) ∧
    Poly (fun i => addressWidth (P i)) := by
  have one := Poly.const 1
  have seven := Poly.const 7
  have eight := Poly.const 8
  have ct₁ : Poly (fun i => 8*(P i).packedBytes 8 (P i).n) :=
    (((eight.mul hn).mul hd).add seven).of_le fun i => by unfold Profile.packedBytes; omega
  have ct₂ : Poly (fun i => 8*(P i).packedBytes 8 8) :=
    (((eight.mul eight).mul hd).add seven).of_le fun i => by unfold Profile.packedBytes; omega
  have body : Poly (fun i => 8*((P i).packedBytes 8 (P i).n + (P i).packedBytes 8 8)) := by
    simp only [Nat.mul_add]
    exact ct₁.add ct₂
  have pk : Poly (fun i => 8*(P i).pkBytes) := by
    refine ((Poly.const 128).add (((hn.mul eight).mul hd).add seven)).of_le ?_
    intro i
    unfold Profile.pkBytes Profile.packedBytes
    omega
  have endKey := (body.add hz).add hf
  have maxKey : Poly (fun i => max (8*(P i).pkBytes)
      (8*((P i).packedBytes 8 (P i).n + (P i).packedBytes 8 8) +
        8*(P i).saltBytes + 8*(P i).secBytes)) :=
    (pk.add endKey).of_le fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have row : Poly (fun i => rowBits (P i)) := by
    exact (((Poly.const 512).mul hn).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (P i)).le)
  have out : Poly (fun i => (P i).secBytes*8) := by simpa only [Nat.mul_comm 8] using hf
  have salt : Poly (fun i => (P i).saltBytes*8) := by simpa only [Nat.mul_comm 8] using hz
  have header := (one.add (hs.add hs)).add row
  have privatePort := ((maxKey.add one).add out).add out
  exact ⟨header.add privatePort,(eight.mul (hn.mul hd)).add ((eight.mul (eight.mul hd)).add salt),
    one.add (body.add (hz.add hf)),hf.add (hf.add hz)⟩

include hw hu hc hq hn hd hs hf hz in
theorem full_sweep_poly :
    Poly (fun i => time (P i) (W i) (U i) (C i) (4*Q i) (Q i)) ∧
    Poly (fun i => space (P i) (W i) (U i) (C i) (4*Q i) (Q i)) := by
  obtain ⟨hp,hl,hr,ha⟩ := profile_lengths hn hd hs hf hz
  exact varying hw hu hc ((Poly.const 4).mul hq) hq hp hs hf hl hr ha

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
