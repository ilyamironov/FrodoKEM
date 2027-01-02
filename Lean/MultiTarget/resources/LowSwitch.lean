import LowFlag
import LowWrapper
import LowFull
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p

open Control.Structural Physical
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "padded" => Label p W (2*Q)
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Detector.link a sz j z (cleanAt v x)

variable (h : Tape p) (T : Table p)
local notation "v₀" => Stage.context z h T
local notation "g₀" => Prod.fst (Wire.splitTape p h)
local notation "b₀" => Stage.blank p
local notation "op" => Coherent.output (w:=W) v₀ T g₀ b₀ (2*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o => link₀ (opv o)
local notation "B" => 2*(Q+Q)+1

/-- Local obligation *between* loading and unloading the enable bit.
The disabled case has a clean zero flag, the active case a one flag. -/
structure Controlled (r : Kind) (V : Unitary reg) : Prop where
  enabled : ∀ o : O, kind o = some r → dec (opv o) = o →
    ∀ x : padded, cost₀ x ≤ B → ∀ y : padded, cost₀ y ≤ B →
      V (Loader.vector (flagged a sz j z o x true)) (flagged a sz j z o y true) =
        op (Coherent.Synth.skip o) (EuclideanSpace.single x 1) y
  disabled : ∀ o : O, kind o ≠ some r → Fixed a sz j z V o

local notation "g" => fun r => Assembly.gate h T (AddressWire.run (guard a sz j r))

theorem switch (r : Kind) {V : Unitary reg} (ok : Controlled a sz j z h T r V) :
    Implements a sz j z h T r (((g r).trans V).trans (g r)) := by
  constructor
  · intro o pick valid x hx y hy
    have f := (flag_pair a sz j z h T r o x).1
    have b := (flag_pair a sz j z h T r o y).2
    rw [decide_eq_true pick] at f b
    have eq : g r (Loader.vector (pt o x)) = Loader.vector (flagged a sz j z o x true) :=
      f.column
    change g r (V (g r (Loader.vector (pt o x)))) (pt o y) = _
    rw [b,eq]
    exact ok.enabled o pick valid x hx y hy
  · intro o off valid x hx
    have f := (flag_pair a sz j z h T r o x).1
    rw [decide_eq_false off,flag_false] at f
    exact (f.next (ok.disabled o off valid x hx)).next f

structure ImplementsEnabled (r : Kind) (e : Engine a sz) : Prop where
  ideal : ∀ i packet h' T', Controlled a sz i packet h' T' r
    (Assembly.gate h' T' (AddressWire.run (e.code i packet)))
  physical : ∀ i packet {t} (c : Coins p t) T', Controlled a sz i packet
    (PrivateCoins.eval c) T' r ((AddressWire.compile c (e.code i packet)).run T')

theorem controlled_without_queryH (r : Kind) (e : Engine a sz)
    (ideal : ∀ i packet h' T', Controlled a sz i packet h' T' r
      (Assembly.gate h' T' (AddressWire.run (e.code i packet))))
    (free : ∀ i packet, .queryH ∉ e.code i packet) :
    ImplementsEnabled a sz r e := by
  refine ⟨ideal,?_⟩
  intro i packet t c T'
  rw [compile_without_queryH c _ (free i packet)]
  exact ideal i packet _ T'

theorem wrap_ok (r : Kind) (e : Engine a sz) (ok : ImplementsEnabled a sz r e) :
    Verified a sz r (wrap a sz r e) := by
  constructor
  · intro i packet h' T'
    rw [wrap_code,AddressWire.run_append,AddressWire.run_append]
    exact switch a sz i packet h' T' r (ok.ideal i packet h' T')
  · intro i packet t c T'
    rw [wrap_code,AddressWire.compile_append,AddressWire.compile_append,
      Route.elementary_seeded _ (guard_elementary a sz i r)]
    exact switch a sz i packet _ T' r (ok.physical i packet c T')

/-- A single unpadded body with the concrete one-hot guards. -/
theorem guarded_body (piece : Kind → Engine a sz)
    (ok : ∀ r, ImplementsEnabled a sz r (piece r)) :
    Machine.ExecutesBody a sz (guarded a sz piece) :=
  executesBody a sz _ (fun r => wrap_ok a sz r (piece r) (ok r))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
