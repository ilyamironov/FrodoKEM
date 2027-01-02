import RoutePinsSize
import RoutePinsSlot
import RouteDecode

/-! Marker inputs from the original common board, including the default
payload for inactive or malformed instructions. -/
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

private theorem pin_eval {p : Profile} (f : Feed p → Bool) (m : Input p)
    (hhot : f .hot = m.hot)
    (hbank : m.digest = (BitRecord.Reply.bitsOf p).symm (fun b => f (.bank b)))
    (hct : (m.ct,m.salt) = Source.ciphertext (p:=p)
      (fun b => if f .active then f (.latch b) else f (.pub (.fallback b))))
    (hslot : m.slot = slotView f)
    (hans : m.reply = fun b => f (.reply b))
    (hmat : ∀ i j k, f (.pub (.matrix i j k)) = (BitVec.ofFin (m.matrix i j)).getLsbD k.val)
    (hkey : ∀ i j k, f (.pub (.key i j k)) = (BitVec.ofFin (m.key.B i j)).getLsbD k.val)
    (k : Pin p) : (pinExpr p k).eval f = pins m k := by
  have hd (b : Fin (8*p.secBytes)) : (digestExpr b).eval f = bytes _ m.digest b := by
    rw [hbank]
    exact congrFun (bank_eval (p:=p) (fun j => f (.bank j))) b
  have hc (b : Source.Position p) : (ctExpr b).eval f = Source.fill (p:=p) (m.ct,m.salt) b := by
    rw [hct,latch_eval]
    rfl
  cases k with
  | hot => exact hhot
  | request k =>
    rw [pinExpr,pins]
    refine tag_eval f rfl rfl hd ?_ k
    intro j
    exact (hc _).trans (saltIndex_eval (m.ct,m.salt) j)
  | stored k =>
    rw [pinExpr,pins,hslot]
    exact tag_eval f (live_eval f).1 (live_eval f).2 (rowDigest_eval f) (rowSalt_eval f) k
  | digest k => exact hd k
  | rowDigest k =>
    rw [pinExpr,pins,hslot]
    exact rowDigest_eval f k
  | matrix i j k => exact hmat i j k
  | key i j k => exact hkey i j k
  | left i j k => exact hc (.inl (i,j,k))
  | right i j k => exact hc (.inr (.inl (i,j,k)))
  | chunk i j k =>
    rw [pinExpr,pins,hslot]
    exact msgChunk_eval (rowMessage_eval f) i j k
  | noise i k =>
    rw [pinExpr,pins,raw,hans]
    refine leWord_eval ?_ i.val k
    intro j
    exact noiseIndex_eval (p:=p) (fun b => f (.reply b)) j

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
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

theorem pinExpr_eval (x : board) (v : Fin U) (k : Pin p) :
    (pinExpr p k).eval (fields a j z i x v) =
      pins (rowInputs a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2 v) k :=
  pin_eval _ _ rfl rfl (ct_eq a j z i x v) rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) k

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
