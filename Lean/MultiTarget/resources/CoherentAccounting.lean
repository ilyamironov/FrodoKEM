import CoherentPublic
import CoherentPayloadSweep
import CoherentBus

/-! Use the concrete address order, the issued instructions and the actual
record height. The resource inequalities here cover only the selector. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Packed.Tick.Sweep
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths : ℕ → ℕ} (a : Source.Family p users widths)
    (j : ℕ) [NeZero (users j)] (cap : ℕ) [NeZero cap]
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)

local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j

theorem direct_monitor (base : Ietf.Primitives) (data : Wire.PublicData p U cap)
    (mode : Public.Mode) (tariff : ℕ) :
    let pkt := (data,MatrixOracle.registered (ofBase p base) data.keys)
    let r := Routed.Joint.programs a j cap pkt (PrivateCoins.eval coin) T
    let instr := Source.Adaptive.Readout.output a j data.keys
    let fit : instr.length ≤ Q := Source.Adaptive.Readout.output_le a j data.keys
    evaluate (BitRecord.Select.direct p) a j cap pkt coin T k (BitRecord.Select.aligned p) mode =
      Hybrid.win (publicTest base (a.strategy j) cap Q Q Q (a.fit j)
        (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode) ∧
    monitorCost (Packed.rows pkt) (Physical.emptyEntry p W) r.height instr fit tariff ≤
      (1+8*Q)*passBound p W U cap Q ∧
    wires p W U cap Q r.height ≤ wires p W U cap Q (2*Q) := by
  intro pkt r instr fit
  refine ⟨public_eq _ (BitRecord.Select.aligned p) a j cap coin T k base data mode,
    monitor_le _ _ _ _ _ _, ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ r.fits) _

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
