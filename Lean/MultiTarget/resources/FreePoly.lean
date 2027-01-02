import FreeScriptCost
import SynthLocal
import WideReadPoly
import CoherentPayloadProfile

/-! Diagonal bounds on both query counts and the weighted script.
The three tariffs can vary independently with the input length. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {P : ℕ → Profile} {W U C Q V X Y : ℕ → ℕ}
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q)
    (hv : Poly V) (hx : Poly X) (hy : Poly Y)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)

include hu hq in
theorem private_poly :
    Poly fun i => (1+8*Q i)*(4*Q i)*(4*U i+10)+(8*Q i+2)*(2*U i+2) := by
  have two := Poly.const 2
  have four := Poly.const 4
  have many := (Poly.const 8).mul hq
  exact ((((Poly.const 1).add many).mul (four.mul hq)).mul ((four.mul hu).add (Poly.const 10))).add
    ((many.add two).mul ((two.mul hu).add two))

include hq in
theorem shared_poly :
    Poly fun i => (1+8*Q i)*(4*Q i)*(16*Q i+10) :=
  (((Poly.const 1).add ((Poly.const 8).mul hq)).mul ((Poly.const 4).mul hq)).mul
    (((Poly.const 16).mul hq).add (Poly.const 10))

include hq hy in
theorem script_poly {body detector : ℕ → ℕ} (hb : Poly body) (ht : Poly detector) :
    Poly fun i => scriptPrice (Q i) (body i) (detector i) (Y i) := by
  have two := Poly.const 2
  have four := (Poly.const 4).mul hq
  have eight := (Poly.const 8).mul hq
  have pass := (four.mul (hb.add (two.mul hy))).add hy
  exact ((((Poly.const 1).add eight).mul pass).add ((eight.add two).mul ht)).add
    ((four.add (Poly.const 5)).mul hy)

include hw hu hc hq hv hx hy hn hd hs hf hz in
theorem price_poly :
    Poly fun i => scriptPrice (Q i)
      ((4*U i+10)*V i+(16*Q i+10)*X i+
        (Coherent.Synth.blocks (P i) (W i) (Q i) +
          WidePort.Sparse.Held.moves (Q i) (8*(P i).seedSEBytes) (8*(P i).secBytes) (8*(P i).saltBytes) +
          2*U i+6)*Y i)
      ((2*U i+2)*V i+(WideRead.Board.operations (P i) (W i) (U i) (C i) (Q i)+5-(2*U i+2))*Y i)
      (Y i) := by
  have zero := Poly.const 0
  have one := Poly.const 1
  have two := Poly.const 2
  have ten := Poly.const 10
  obtain ⟨hp,latch,reply,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have row : Poly (fun i => rowBits (P i)) :=
    (((Poly.const 512).mul hn).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (P i)).le)
  have addr : Poly (fun i => bits (P i)) := hp.of_le (by
    intro i
    unfold portWidth
    omega)
  have blocks := Coherent.Synth.count_poly hs hf hz row addr hw hq
  have held := (BitSparse.Read.polynomial (two.mul (hq.add hq)) (hf.add (hf.add hz)) hs hf
    hp addr zero hw one one).2.1
  have operations := (WideRead.Board.varying hu hc hw hq zero zero hf hs hz row addr latch reply he).2.2
  have localOps : Poly (fun i => WideRead.Board.operations (P i) (W i) (U i) (C i) (Q i)+5-(2*U i+2)) :=
    (operations.add (Poly.const 5)).of_le (fun _ => Nat.sub_le _ _)
  have calls := (((Poly.const 4).mul hu).add ten).mul hv
  have probes := (((Poly.const 16).mul hq).add ten).mul hx
  have retained := ((blocks.add held).add (two.mul hu)).add (Poly.const 6)
  exact script_poly hq hy ((calls.add probes).add (retained.mul hy))
    ((((two.mul hu).add two).mul hv).add (localOps.mul hy))

include hw hu hc hq hv hx hy hn hd hs hf hz in
theorem accounts_poly :
    Poly (fun i => (1+8*Q i)*(4*Q i)*(4*U i+10)+(8*Q i+2)*(2*U i+2)) ∧
    Poly (fun i => (1+8*Q i)*(4*Q i)*(16*Q i+10)) ∧
    Poly (fun i => scriptPrice (Q i)
      ((4*U i+10)*V i+(16*Q i+10)*X i+
        (Coherent.Synth.blocks (P i) (W i) (Q i) +
          WidePort.Sparse.Held.moves (Q i) (8*(P i).seedSEBytes) (8*(P i).secBytes) (8*(P i).saltBytes) +
          2*U i+6)*Y i)
      ((2*U i+2)*V i+(WideRead.Board.operations (P i) (W i) (U i) (C i) (Q i)+5-(2*U i+2))*Y i)
      (Y i)) :=
  ⟨private_poly hu hq,shared_poly hq,price_poly hw hu hc hq hv hx hy hn hd hs hf hz⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free
