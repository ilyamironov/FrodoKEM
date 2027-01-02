import LowGuard
import LowEnable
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

/-- The flag is the first clean bit of the existing selector bank. -/
def flagged (o : O) (x : padded) (b : Bool) : reg :=
  let y := pt o x
  (y.1,y.2.1,put y.2.2 (enable a sz j) b)

theorem flag_false (o : O) (x : padded) : flagged a sz j z o x false = pt o x := by
  simp only [flagged,put_off]

theorem flag_read (o : O) (x : padded) (b : Bool) :
    (flagged a sz j z o x b).2.2 (enable a sz j) = b := by
  have zero : (pt o x).2.2 (enable a sz j) = false :=
    scratch_read a sz j z (clear p,Free.blank p U,cleanAt (opv o) x) _
  simp only [flagged,put_here,zero,Bool.false_xor]

theorem tag_read (o : O) (x : padded) (b : Bool) :
    (fun i => (flagged a sz j z o x b).2.2 (Route.wire a sz j 0 (.op i))) =
      Pulse.Payload.hot (Pulse.Payload.parts o).op := by
  funext i
  have ne : Route.wire a sz j 0 (.op i) ≠ enable a sz j := (scratch_ne_wire a sz j _ _ _).symm
  exact (other _ _ ne).trans
    (Route.wire_value a sz j z 0 (clear p,Free.blank p U,cleanAt (opv o) x) (.op i))

theorem flag_moves (r : Kind) (o : O) (x : padded) (b : Bool) :
    Moves (Assembly.gate h T (AddressWire.run (guard a sz j r)))
      (flagged a sz j z o x b) (flagged a sz j z o x (b ^^ decide (kind o = some r))) := by
  have m := guard_moves a sz j r h T (flagged a sz j z o x b)
  rw [tag_read,parity_tag] at m
  simp only [flagged,put_put] at m ⊢
  exact m

theorem flag_pair (r : Kind) (o : O) (x : padded) :
    let e := decide (kind o = some r)
    let g := Assembly.gate h T (AddressWire.run (guard a sz j r))
    Moves g (pt o x) (flagged a sz j z o x e) ∧
    Moves g (flagged a sz j z o x e) (pt o x) := by
  have f := flag_moves a sz j z h T r o x false
  have g := flag_moves a sz j z h T r o x (decide (kind o = some r))
  rw [Bool.false_xor,flag_false] at f
  rw [Bool.xor_self,flag_false] at g
  exact ⟨f,g⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
