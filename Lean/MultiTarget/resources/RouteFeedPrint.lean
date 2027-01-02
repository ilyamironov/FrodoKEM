import RouteBoard
import RouteNumbers
import RoutePickPrint
import RoutePacket

/-! Uniform indexed printing of the operand expressions. The fixed
opcode loop has 20 entries. The selected-user loop instead reads the
user count at the current family index. All public data are supplied
as single literal bits of the serialized packet. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (formulaGates missing plan index0 safe)
open Formula (Scanned)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {d : ℕ} {L : ℕ → ℕ}
local notation "In" => packetInput p users caps true
local notation "G" => formulaGates p
local notation "Z" => missing p

variable (offset : Counter (packetInput p users caps true) d (fun j _ _ => L j))
    {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))
    {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ} (idx : Counter (packetInput p users caps true) d f)

local notation "src" => fun j z r t => L j + Fin.val (wire a sz j (i j z r) t)
local notation "v₀" => fun j z r => index0 (users j) (f j z r)

private def activeReader : Scanned In d Z (fun j z r => plan p (src j z r)
    (pick Tap.op 15)) := by
  let reg := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let atK := (offset.weakenBy 2).add ((opNumber a sz 0).add reg)
  exact pickReader (p:=p) (N:=fun _ => 20) (I:=fun j => Tap p (users j))
    (s:=src) (f:=fun _ => Tap.op) (v:=fun _ _ _ => 15)
    (Counter.const 20) (Counter.const 15) (offset.add (opNumber a sz 15)) atK
    (by intros; rfl)

private def userReader : Scanned In d Z (fun j z r => plan p (src j z r)
    (pick Tap.user (v₀ j z r))) := by
  let reg := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let atK := (offset.weakenBy 2).add (userNumber a sz reg)
  let v := safe idx sz.users
  exact pickReader (p:=p) (N:=users) (I:=fun j => Tap p (users j))
    (s:=src) (f:=fun _ => Tap.user) (v:=v₀)
    (usersCount a sz) v (offset.add (userNumber a sz v)) atK (by intros; rfl)

def feedReader (b : Feed p) : Scanned In d Z (fun j z r => plan p (src j z r)
    (fromTap z (v₀ j z r) b)) := by
  cases b with
  | active => exact activeReader a sz (i:=i) offset
  | hot =>
    let zero := (Read.lt (safe idx sz.users) (Counter.const 1)).congr
      (g:=fun j z r => decide ((v₀ j z r).val = 0)) (by intros; simp)
    exact Scanned.lut G (Read.const (fun (a b d : Bool) => if a then b else d))
      (activeReader a sz (i:=i) offset) (userReader a sz (i:=i) offset idx) (Scanned.bit G zero)
  | bank b => exact Scanned.leaf G (offset.add (bankNumber a sz (safe idx sz.users) b))
  | reply b => exact Scanned.leaf G (offset.add (replyNumber a sz b))
  | latch b => exact Scanned.leaf G (offset.add (latchNumber a sz b))
  | slot b => exact Scanned.leaf G (offset.add (slotNumber a sz slot b))
  | pub l => exact Scanned.bit G (literalReader sz idx l)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
