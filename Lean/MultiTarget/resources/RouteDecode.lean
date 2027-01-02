import RouteTypes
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
open Source (Cipher)
open Source.Adaptive (readHot)
open Pulse.Payload (readParts readCode)

private theorem operand_parts {p : Profile} {u c w : ℕ} [NeZero u] [NeZero c]
    (z : Packet p u c) (r : Pulse.Payload.Parts p w u) (d : ℕ) :
    Coherent.Synth.operand (w:=w) z ((readCode r).map fun y => (y,d)) =
      if r.op.val = 15 then (readHot r.user,Source.ciphertext r.latch)
      else (0,z.1.body (0,0),z.1.salt (0,0)) := by
  unfold readCode
  have h := r.op.isLt
  generalize r.op.val = n at *
  interval_cases n <;> rfl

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
local notation "parts₀" => readParts (p:=p) (w:=W) (u:=U) (4*Q)
local notation "argument" => Coherent.Synth.operand (w:=W) z
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)

theorem ct_eq (x : board) (v : Fin U) :
    let f := fields a j z i x v
    let m := rowInputs a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2 v
    (m.ct,m.salt) = Source.ciphertext (p:=p)
      (fun b => if f .active then f (.latch b) else f (.pub (.fallback b))) := by
  change (argument (dec x.2.2.2.2.1)).2 = Source.ciphertext (p:=p)
    (fun b => if decide ((parts₀ x.2.2.2.2.1).op.val = 15) then
      (parts₀ x.2.2.2.2.1).latch b else Source.fill (p:=p) (z.1.body (0,0),z.1.salt (0,0)) b)
  rw [Pulse.Payload.decode,operand_parts]
  split <;> rename_i h <;> simp only [h,decide_true,decide_false,ite_true,Bool.false_eq_true,
    ite_false,Source.ciphertext_roundtrip]

theorem hot_eq (x : board) (v : Fin U) :
    let f := fields a j z i x v
    f .hot = decide (v = if f .active then readHot (parts₀ x.2.2.2.2.1).user else 0) := by
  change decide (v = (argument (dec x.2.2.2.2.1)).1) =
    decide (v = if decide ((parts₀ x.2.2.2.2.1).op.val = 15) then
      readHot (parts₀ x.2.2.2.2.1).user else 0)
  rw [Pulse.Payload.decode,operand_parts]
  split <;> rename_i h <;> simp only [h,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
