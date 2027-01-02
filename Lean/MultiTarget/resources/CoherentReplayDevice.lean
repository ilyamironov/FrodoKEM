import CoherentReplayCost
import UniformAdjoint

/-! Physical implementations of the history-to-payload transformation
and its inverse. These use no oracle lookups. All work bits in the
temporary bank return to zero, even for a nonzero output accumulator. -/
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
variable {t N : ℕ} [NeZero u] (d : Public p u c) (e : Physical.Entry p w)
    (n b : ℕ) (A : Pass) (i : ℕ) (ops : List (Opcode p))

abbrev Placement (N : ℕ) :=
  Wiring (HistoryPin p w n) (Pulse.Payload.Pin p w u b) (controller d e n b A i ops).Room N

def gates (a : Placement d e n b A i ops N) : List (Op p N) :=
  ((controller d e n b A i ops).emit a (Header p)).map Op.localGate

theorem primitives (a : Placement d e n b A i ops N) (h : ops.length ≤ t) (q : ℕ) :
    blockPhysical q (gates d e n b A i ops a) ≤ time p w u c b t + 1 := by
  have g := (controller d e n b A i ops).length a (Header p)
  have z := (controller_cost d e n b A i ops h).1
  rw [gates,physical_eq,price_eq ((controller d e n b A i ops).plain a _)]
  omega

theorem both_cost (a : Placement d e n b A i ops N) (h : ops.length ≤ t) (q : ℕ) :
    let gs := gates d e n b A i ops a
    blockPhysical q gs + blockPhysical q (daggerBlock gs) ≤ 2*(time p w u c b t + 1) := by
  intro gs
  rw [dagger_cost,two_mul]
  exact Nat.add_le_add (primitives d e n b A i ops a h q) (primitives d e n b A i ops a h q)

def wiresNeeded := n * Physical.entryWidth p w +
  (payloadWidth p w u b + (controller d e n b A i ops).bits)

def placement : Placement d e n b A i ops (wiresNeeded d e n b A i ops) := by
  let dev := controller d e n b A i ops
  letI := dev.finite
  letI := dev.rank
  let E := HistoryPin p w n ⊕ Pulse.Payload.Pin p w u b ⊕ dev.Room
  have h : Fintype.card E = wiresNeeded d e n b A i ops := by
    rw [show Fintype.card E = _ from Fintype.card_sum, Fintype.card_sum, cardPayload,
      Fintype.card_fin]
    rfl
  exact Wiring.fromEquiv ((Rank.enum E).symm.trans (finCongr h))

theorem workspace (h : ops.length ≤ t) :
    wiresNeeded d e n b A i ops ≤ n * Physical.entryWidth p w +
      (payloadWidth p w u b + space p w u c b t) :=
  Nat.add_le_add_left (Nat.add_le_add_left (controller_cost d e n b A i ops h).2 _) _

variable (a : Placement d e n b A i ops N) (h : Tape p) (T : Table p)
    (x : Register p N) (clean : ∀ j, x.2 (a.tmp j) = false)
    (z : Physical.Label p w n) (hx : x.2 ∘ a.src = Physical.records e n z)
    (ha : Pulse.index A ≤ b) (hi : i ≤ b)

include clean hx ha hi in
theorem pull :
    Fetch.Pull h T (gates d e n b A i ops a) x
      (Hardware.add a.dst x (Pulse.Payload.encode b (select d ops A i (tags n z)))) := by
  intro ψ
  have eq := (controller d e n b A i ops).ok a x clean ψ
  rw [hx,result _ _ _ _ _ _ _ _ ha hi] at eq
  rw [gates,block_eq]
  exact eq

include clean hx ha hi in
theorem reverse :
    Fetch.Pull h T (daggerBlock (gates d e n b A i ops a))
      (Hardware.add a.dst x (Pulse.Payload.encode b (select d ops A i (tags n z)))) x := by
  intro ψ
  rw [dagger_run]
  have eq := pull d e n b A i ops a h T x clean z hx ha hi
    ((Assembly.gate h T (block (gates d e n b A i ops a))).symm ψ)
  rw [LinearIsometryEquiv.apply_symm_apply] at eq
  exact eq.symm

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
