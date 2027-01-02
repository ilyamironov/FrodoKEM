import SpreadBridge
import SelectProbe

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool

open Physical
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
variable (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "bank₀" => digest z ht
local notation "hits" => Coherent.Synth.liveFlags cx W Q k₀ ℓ («d»:=2*Q) le_rfl coin T z
local notation "choice" => Coherent.Synth.chosen coin T z

private theorem answer_live (v : F) (x : padded)
    (hx : Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1) :
    SynthScan.mask cx rs (v,blankRow,(tab).label x) (hits v blankRow x).2 =
      value (cx).encode (choice (dec v) x) := by
  let arg := fun s : Y => Coherent.Synth.operand (w:=W) z (dec s.1)
  let vis := Control.visible _ _ (2*Q) x
  let V := Stage.context z ht T
  let g := Prod.fst (Wire.splitTape p ht)
  exact SynthScan.mask_action cx rs (v,blankRow,(tab).label x) _ V
    (arg (v,blankRow,(tab).label x)).1 (arg (v,blankRow,(tab).label x)).2.1
    (arg (v,blankRow,(tab).label x)).2.2 vis.2.1 vis.2.2
    (Nat.le.step hx) (SynthScan.board_label cx (BitRecord.Select.aligned p) W Q k₀ ℓ le_rfl x)
    (SynthScan.hits z.1.keys z.2 (fun _ => g ∘ z.1.keys)
      (fun s => (arg s).1) (fun s => (arg s).2.1) (fun s => (arg s).2.2)
      rs T (v,blankRow,(tab).label x) V rfl (fun _ _ => rfl))

private theorem endpoint (v : F) (x : padded) (hx : Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1) :
    let s : Y := (v,blankRow,(tab).label x)
    let new := QROM.wordXor (fun _ => false : Bits M)
      (SynthScan.hit (SynthScan.seeds rs) (SelectScan.flags a j z bank₀) T s)
    E (step a j (caps:=caps) (clear p,bank₀,(SynthScan.idle p,new),(fun _ => false : Ans),s)) =
      pad a sz j (SelectScan.marked a sz j z T coin v x) := by
  dsimp only
  unfold SelectScan.flags
  rw [Free.uncode_digest]
  have zero (b : Bits M) : QROM.wordXor (fun _ => false) b = b := by
    funext i
    simp [QROM.wordXor]
  simp only [zero,Bool.false_xor,step,SynthScan.write]
  unfold SelectScan.marked
  rw [← answer_live a j z T coin v x hx]
  rfl

local notation "V₀" => fun xs => Assembly.gate ht T (AddressWire.run xs)
local notation "V₁" => fun xs => Shared.Circuit.run T (AddressWire.compile coin xs)

/-- The complete elementary preparation reaches the old selection boundary
    on every live column. Both reverse traversals restore the clean input. -/
theorem reach (v : F) (x : padded) (hx : Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1) :
    let start := pad a sz j (Detector.link a sz j z (cleanAt v x))
    let chosen := pad a sz j (SelectScan.marked a sz j z T coin v x)
    Moves (V₀ (prepare a sz j z)) start chosen ∧
    Moves (V₀ (unprepare a sz j z)) chosen start ∧
    Moves (V₁ (prepare a sz j z)) start chosen ∧
    Moves (V₁ (unprepare a sz j z)) chosen start := by
  have got := bridge a sz j z ht T coin (fun _ => false)
    (v,blankRow,(tab).label x) (fun _ => false)
  dsimp only at got
  rw [endpoint a sz j z T coin v x hx] at got
  exact got

/-- A history update leaves the flags and answer unchanged. Starting
    with those original bits, both implementations clear the workspace
    and preserve the updated history. -/
theorem unprepare_updated (v : F) (x : padded)
    (hx : Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1) :
    let y := Coherent.Synth.update W coin T z (dec v) x
    let written := E (clear p,bank₀,(hits v blankRow x,
      value (cx).encode (choice (dec v) x),v,blankRow,(tab).label y))
    let done := pad a sz j (Detector.link a sz j z (cleanAt v y))
    Moves (V₀ (unprepare a sz j z)) written done ∧
    Moves (V₁ (unprepare a sz j z)) written done := by
  obtain ⟨hflags,hpick,hcost⟩ := SelectScan.retain a j z T coin v x
  obtain ⟨_,undo,_,undo'⟩ := reach a sz j z T coin v
    (Coherent.Synth.update W coin T z (dec v) x) (hcost.le.trans hx)
  unfold SelectScan.marked at undo undo'
  rw [hflags,hpick] at undo undo'
  exact ⟨undo,undo'⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
