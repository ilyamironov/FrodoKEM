import PublicGenReplay
import PublicOpRoute
import PublicOpState
import PublicOpLayer
import PublicStack

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source (Cipher)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime rows)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ}
open Control.Structural (Pass)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time

def opcodeRows (d : ℕ) : OpcodeRows a d C := by
  letI : ∀ i, NeZero ((ofFamily a sz).u i) := hu
  letI : ∀ i, NeZero ((ofFamily a sz).c i) := hc
  intro op
  exact Step.layerReader (ofFamily a sz) (Step.stateRows (ofFamily a sz) (d+2+2) op)
    (Step.routes (ofFamily a sz) (d+2+2+2) op) (Step.remaining a sz d)

def phaseAt (r : List ℕ) : Pass :=
  if atReg 2 r < 1 then .boot else if atReg 2 r < 2 then .pre (atReg 1 r) else .post (atReg 1 r)

def complete : Pending a 3 C phaseAt (atReg 0) where
  time := by
    let A := (boot (d:=1) a sz (opcodeRows a sz 3)).time
    let B := (pre (d:=1) a sz (opcodeRows a sz 3)).time
    let D := (post (d:=1) a sz (opcodeRows a sz 3)).time
    let reg := Counter.reg (input:=PacketBits p U C) (d:=3) ⟨2,by decide⟩
    refine ((Read.lt reg (Counter.const 1)).chooseCounter A
      ((Read.lt reg (Counter.const 2)).chooseCounter B D)).congr ?_
    intro i z r _
    simp only [decide_eq_true_eq,phaseAt]
    split <;> first | rfl | split <;> rfl
  opcode := opcodeRows a sz 3

abbrev Point (q : ℕ) := SynthReader.Selector.Phase q × Fin (4*q)

def address (j : Point q) : List ℕ :=
  match j.1 with
  | .inl _ => [j.2.val,0,0]
  | .inr (.inl k) => [j.2.val,k.val,1]
  | .inr (.inr k) => [j.2.val,k.val,2]

def reserve (q : ℕ) := 16*q+7
theorem address_spec (j : Point q) :
    phaseAt (address j) = SynthReader.Selector.pass j.1 ∧ atReg 0 (address j) = j.2.val ∧
    (address j).length = 3 ∧ (store (address j) []).length ≤ reserve q := by
  rw [Stack.stack_bits]
  rcases j with ⟨(_|_|_),j⟩ <;> exact ⟨rfl,rfl,rfl,by simp [address,reserve];omega⟩
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
