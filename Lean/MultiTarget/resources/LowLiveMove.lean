import LowReach
import FlatLive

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
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool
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

local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Route.pad a sz j (Detector.link a sz j z (cleanAt v x))
local notation "xs" => Route.lift a sz j (selection a sz j z)

variable (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "V₀" => fun ops => Assembly.gate ht T (AddressWire.run ops)
local notation "V₁" => fun ops => Shared.Circuit.run T (AddressWire.compile coin ops)
local notation "act₀" => Coherent.Synth.update W coin T z

private theorem move (v : F) (x y : padded)
    (hx : cost₀ x ≤ 2*(Q+Q)+1) (hy : cost₀ y ≤ 2*(Q+Q)+1)
    (step : Moves (V₀ (Route.Flat.orderedCode a sz j))
      (SelectScan.marked a sz j z T coin v x) (SelectScan.marked a sz j z T coin v y)) :
    Moves (V₀ xs) (link₀ v x) (link₀ v y) ∧ Moves (V₁ xs) (link₀ v x) (link₀ v y) := by
  obtain ⟨f,_,f',_⟩ := reach a sz j z T coin v x hx
  obtain ⟨_,k,_,k'⟩ := reach a sz j z T coin v y hy
  have real : Moves (V₁ (Route.Flat.orderedCode a sz j))
      (SelectScan.marked a sz j z T coin v x) (SelectScan.marked a sz j z T coin v y) := by
    dsimp only
    rw [Route.Flat.seeded_write]
    exact step
  have go := (Route.lift_logical a sz j (selection a sz j z) ht T)
  have go' := (Route.lift_seeded a sz j (selection a sz j z) coin T)
  refine ⟨Moves.along ?_ go,Moves.along ?_ go'⟩
  · rw [selection,AddressWire.run_append,AddressWire.run_append]
    exact (f.next step).next k
  · rw [selection,AddressWire.compile_append,AddressWire.compile_append]
    exact (f'.next real).next k'

/-- A canonical selection transposes exactly the addressed history entry.
    The old entry may be occupied, and the index need not be in range. -/
theorem active (v : F) (x : padded) (hx : cost₀ x ≤ 2*(Q+Q)+1)
    (user : Fin U) (ct : Source.Cipher p) (idx : ℕ)
    (hit : dec v = some (.select user ct,idx)) (enc : v = opv (some (.select user ct,idx))) :
    let y := act₀ (dec v) x
    Moves (V₀ xs) (link₀ v x) (link₀ v y) ∧ Moves (V₁ xs) (link₀ v x) (link₀ v y) :=
  move a sz j z T coin v x _ hx ((SelectScan.retain a j z T coin v x).2.2.le.trans hx)
    (Route.Flat.write_active a sz j z T coin v x user ct idx hit enc)

/-- Every pass of the uncomputation also runs on disabled inputs. -/
theorem inactive (v : F) (x : padded) (hx : cost₀ x ≤ 2*(Q+Q)+1)
    (off : v (.inl 15) = false) :
    Moves (V₀ xs) (link₀ v x) (link₀ v x) ∧ Moves (V₁ xs) (link₀ v x) (link₀ v x) :=
  move a sz j z T coin v x x hx hx (Route.Flat.write_inactive a sz j z T coin v x off)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
