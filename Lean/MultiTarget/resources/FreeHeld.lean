import FreeHeldRun

/-! The held-slot query on a public script. Its outer control reads the
selected instruction. The private port is clean between consecutive
requests and at the end, including the inactive branch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit PrivateCoins Assembly QuantumChallengeCell
open Physical.HeaderGate WidePort WidePort.Sparse Coherent Coherent.Synth
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (p : Profile) (w u q k l : ℕ) [NeZero u] [LinearOrder (Derive p)]
local notation "F" => Word (Pins.Code p w u q)
local notation "B" => rowBits p
local notation "Y" => Bits (l+1)
local notation "test" => (fun v : F => reads (Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q) v))
local notation "turn" => Turn.turnGate p w q k
local notation "bodyOps" => Held.middle p w q k
local notation "I" => Full.Target p (Held.span p w q k)
local notation "base" => Hold.localStep test B Y p
local notation "mid" => Hold.compile test B Y bodyOps

def held : Program p (FreeDetect.Port p × Stack p w u q k l) :=
  .seq (base turn) (.seq mid (base (turn).symm))

theorem held_ok {d : ℕ} (le : d ≤ 2*q) {t : ℕ} (coin : Coins p t)
    (h : Tape p) (T : Table p) (ha : WidePort.answer coin = WidePort.specification h) :
    Along (FreeDetect.ext p) ((Coherent.Synth.route (u:=u) w q k l le coin reads (request w)).run T)
      (gate h T (held p w u q k l)) := by
  rw [Coherent.Synth.route,Shared.Circuit.Predicate.control_run,Wide.Common.Direct.execute,Shared.Circuit.reserve_run]
  have lifted := (Hold.localStep_ok test B Y h T turn).then_gate
    ((Hold.compile_ok test B Y coin h T ha bodyOps (private_only p w q k)).then_gate
      (Hold.localStep_ok test B Y h T (turn).symm))
  rw [Hold.guarded_trans,Hold.guarded_trans] at lifted
  exact lifted

open StructPort QuantumSparseStorage.SlotGates

theorem held_private : (block bodyOps).weighted 1 0 0 = 2 := by
  have loc {r : ℕ} (xs : List (Local (Header p) r)) :
      (block (xs.map Op.localGate)).weighted 1 0 0 = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change 0 + (block (xs.map Op.localGate)).weighted 1 0 0 = 0
      rw [ih]
  have word {r : ℕ} (b : ℕ) (g : Fin b → Local (Header p) r) (is : List (Fin b)) :
      (block (is.map fun i => Op.localGate (g i))).weighted 1 0 0 = 0 := by
    rw [← Function.comp_def,← List.map_map]
    exact loc _
  unfold Held.middle BitSparse.Packed.core StructPort.Measured.ops
  erw [Placement.weighted_lift]
  simp only [Route.query,Cell.read,Cell.lookup,Route.updateOps,Route.prekey,
    Cell.gates,Cell.controlledXor,Cell.bitOps]
  repeat first | erw [StructPort.hash_cost] | erw [Placement.cat_calls]
  repeat erw [loc]
  erw [word]
  rfl

theorem held_price (v x y : ℕ) :
    (held p w u q k l).weighted v x y = 4*v + ((bodyOps).length+3)*y := by
  change y + ((mid).weighted v x y + y) = _
  rw [Hold.compile_price,held_private]
  ring

theorem held_calls : (held p w u q k l).calls = 4 := by
  rw [Program.weighted_calls,held_price]
  simp

theorem held_bound (v x y : ℕ) :
    (held p w u q k l).weighted v x y ≤
      4*v + (Held.moves q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)+3)*y := by
  rw [held_price]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right y
    (Nat.add_le_add_right (Held.middle_cost p w q k) 3)) _

end
end Frodo.Security.SeedOnly.UniformGate.Free
