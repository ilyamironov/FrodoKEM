import FreeWidthPoly
import CoherentPayloadSweep

/-! Indexed execution adds one register for the instruction selector.
The same wires serve all phases, ticks and inverse executions. -/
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
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

def selectorBits (p : Profile) (w u c q : ℕ) :=
  portWidth p + Packed.Tick.Sweep.wires p w u c q (2*q)

def indexedBits (p : Profile) (w u c q k l : ℕ) :=
  selectorBits p w u c q + boardBits p w u q k l

def indexedJointBits (p : Profile) (w u c q k l : ℕ) :=
  Nat.clog 2 (2*(q+q)+2) + indexedBits p w u c q k l

section
variable (p : Profile) (w u c q k l : ℕ)
local notation "B" => (Bank p u × Port p × Port p) × Port p × Coherent.Synth.Hardware p w u q k l
local notation "selector" => Packed.Tick.Sweep.wires p w u c q

theorem indexed_width_of_le {n : ℕ} (hn : n ≤ 2*q) :
    Storage.bits (Register p (selector n) × B) ≤ indexedBits p w u c q k l := by
  have h : selector n ≤ selector (2*q) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
  exact product ((UniformGate.width p _).trans (Nat.add_le_add_left h _)) (board_width p w u q k l)

theorem indexed_joint_width_of_le {n : ℕ} (hn : n ≤ 2*q) :
    Storage.bits (Assembly.Joint (q+q) (Register p (selector n) × B)) ≤
      indexedJointBits p w u c q k l :=
  (Assembly.joint_bits _ _).trans (Nat.add_le_add_left (indexed_width_of_le p w u c q k l hn) _)

theorem indexed_width :
    Storage.bits (Register p (selector (2*q)) × B) ≤ indexedBits p w u c q k l :=
  indexed_width_of_le p w u c q k l le_rfl

theorem indexed_joint_width :
    Storage.bits (Assembly.Joint (q+q) (Register p (selector (2*q)) × B)) ≤
      indexedJointBits p w u c q k l :=
  indexed_joint_width_of_le p w u c q k l le_rfl
end

variable {P : ℕ → Profile} {W U C Q K L : ℕ → ℕ}
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (hk : Poly K) (hl : Poly L)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes) (hf : Poly fun i => 8*(P i).secBytes)
    (hz : Poly fun i => 8*(P i).saltBytes)

include hw hu hc hq hn hd hs hf hz in
theorem selector_poly :
    Poly (fun i => selectorBits (P i) (W i) (U i) (C i) (Q i)) := by
  obtain ⟨hp,latch,reply,he⟩ := Packed.Tick.profile_lengths hn hd hs hf hz
  have one := Poly.const 1
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add he))).add hf)
  have hL := (Packed.Tick.lengths_poly hw hu hc ((Poly.const 4).mul hq) hq hp hs hf latch reply he).1
  have hS := (Packed.Tick.full_sweep_poly hw hu hc hq hn hd hs hf hz).2
  exact hp.add ((((Poly.const 2).mul hq).mul hE).add (hL.add hS))

private theorem add_selector
    (sel : Poly fun i => selectorBits (P i) (W i) (U i) (C i) (Q i))
    (width : Poly (fun i => boardBits (P i) (W i) (U i) (Q i) (K i) (L i)) ∧
      Poly (fun i => jointBits (P i) (W i) (U i) (Q i) (K i) (L i))) :
    Poly (fun i => indexedBits (P i) (W i) (U i) (C i) (Q i) (K i) (L i)) ∧
    Poly (fun i => indexedJointBits (P i) (W i) (U i) (C i) (Q i) (K i) (L i)) := by
  refine ⟨sel.add width.1,(sel.add width.2).of_le ?_⟩
  intro i
  exact (Nat.add_left_comm _ _ _).le

include hw hu hc hq hk hl hn hd hs hf hz in
theorem indexed_poly :
    Poly (fun i => indexedBits (P i) (W i) (U i) (C i) (Q i) (K i) (L i)) ∧
    Poly (fun i => indexedJointBits (P i) (W i) (U i) (C i) (Q i) (K i) (L i)) :=
  add_selector (selector_poly hw hu hc hq hn hd hs hf hz) (board_poly hw hu hq hk hl hn hd hs hf hz)

local notation "need" => (fun i => SynthField.need (P i) (W i))
local notation "tail" => (fun i => WideRead.Board.reserve (P i) (W i) (U i) (C i) (Q i))

include hw hu hc hq hn hd hs hf hz in
theorem indexed_polynomial :
    Poly (fun i => indexedBits (P i) (W i) (U i) (C i) (Q i) (need i) (tail i)) ∧
    Poly (fun i => indexedJointBits (P i) (W i) (U i) (C i) (Q i) (need i) (tail i)) :=
  add_selector (selector_poly hw hu hc hq hn hd hs hf hz) (board_polynomial hw hu hc hq hn hd hs hf hz)

end
end Frodo.Security.SeedOnly.UniformGate.Free
