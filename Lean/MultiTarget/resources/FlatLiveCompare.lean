import FlatLive
import SelectVerified

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option pp.maxSteps 480
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "E" => label a sz j z
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool

open Control.Structural Physical
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "padded" => Label p W (2*Q)
local notation "tab" => Wide.Common.layout cx W Q S ℓ («d»:=2*Q) le_rfl
local notation "blankRow" => (fun _ : Fin (rowBits p) => false)
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl

local notation "reg" => AddressWire.Space p (width a sz j+1)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Route.pad a sz j (Detector.link a sz j z (cleanAt v x))
local notation "xs" => code a sz j z

section
variable (h : Tape p) (T : Table p)
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "base" => loaded a sz j z h T
local notation "load" => fun A i x => Route.pad a sz j (base A i x)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

/-- Direct comparison with an implementation of the original unpadded
    selection contract. Both implementations act on the entire live state. -/
theorem Correct.agrees {V : Unitary reg}
    {V' : Unitary (AddressWire.Space p (placeWidth a sz j+1))}
    (ok : Correct a sz j z h T V) (other : SelectScan.Correct a sz j z h T V')
    (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    V (sumState (load A i) v) = sumState (Route.pad a sz j) (V' (sumState (base A i) v)) := by
  rw [ok.superposition a sz j z h T A ha i hi v hv,
    other.superposition a sz j z h T A ha i hi v hv]
  exact extend_sum (base A i) (Route.pad a sz j) _

theorem ideal_agrees (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    Assembly.gate h T (AddressWire.run xs) (sumState (load A i) v) =
      sumState (Route.pad a sz j)
        (Assembly.gate h T (SelectScan.program a sz j z AddressWire.run) (sumState (base A i) v)) :=
  (ideal_correct a sz j z h T).agrees a sz j z h T
    (SelectScan.ideal_correct a sz j z h T) A ha i hi v hv
end

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "R" => Routed.Joint.programs a j (caps j) z ht T
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "base" => loaded a sz j z ht T
local notation "load" => fun A i x => Route.pad a sz j (base A i x)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

theorem compiled_agrees (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    Shared.Circuit.run T (AddressWire.compile coin xs) (sumState (load A i) v) =
      sumState (Route.pad a sz j)
        (Assembly.gate h T (SelectScan.program a sz j z (AddressWire.seeded coin))
          (sumState (base A i) v)) :=
  (seeded_correct a sz j z T coin).agrees a sz j z ht T
    (SelectScan.seeded_correct a sz j z h T coin) A ha i hi v hv

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
