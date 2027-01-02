import RouteBoard
import SelectRow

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
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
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
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ

private theorem raw_tag (v : SlotGates.Slot B (8*p.seedSEBytes) → Bool) :
    value (cx).encode ((SynthScan.unpackSlot p v).map Prod.fst) (.inl ()) = v (.inl ()) := by
  cases h : v (.inl ()) <;> simp only [SynthScan.unpackSlot,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private theorem raw_bit (v : SlotGates.Slot B (8*p.seedSEBytes) → Bool) (k : Fin B) :
    value (cx).encode ((SynthScan.unpackSlot p v).map Prod.fst) (.inr k) =
      (v (.inl ()) && v (.inr (.inl k))) := by
  cases h : v (.inl ()) with
  | false => simp only [SynthScan.unpackSlot,h,Bool.false_eq_true,ite_false]; rfl
  | true =>
    simp only [SynthScan.unpackSlot,h,ite_true,Bool.true_and]
    let payload := fun l : Fin B => v (.inr (.inl l))
    exact (BitRecord.Select.aligned p (SynthScan.decodeAddress p payload) k).trans
      (congrFun (SynthScan.address_projection p payload) k)

/-- A tagged address. Only the occupancy tag determines whether the
    address bits are visible, including for a row with no seed. -/
def selected (x : board) (i : Fin M) : Val B → Bool :=
  value (cx).encode (((rs) x.2.2.2.2 i).map Prod.fst)

theorem selected_tag (x : board) (i : Fin M) :
    selected a j (caps:=caps) x i (.inl ()) = values a j (caps:=caps) i x (.slot (.inl ())) :=
  raw_tag (p:=p) (fun b => values a j (caps:=caps) i x (.slot b))

theorem selected_bit (x : board) (i : Fin M) (k : Fin B) :
    selected a j (caps:=caps) x i (.inr k) = (values a j (caps:=caps) i x (.slot (.inl ())) &&
      values a j (caps:=caps) i x (.slot (.inr (.inl k)))) :=
  raw_bit (p:=p) (fun b => values a j (caps:=caps) i x (.slot b)) k

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
