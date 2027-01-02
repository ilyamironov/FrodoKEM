import PublicPlacement
import PublicPlacementFlag
import PublicPlacementWidth
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact
open Compact.Placement

def outputBit (x : Z) :=
  WideRead.Board.result W U cap Q S x.2.2.2.2.2.2.2

theorem output_event (x : Z) :
    outputBit a j (caps:=caps) x = true ↔ x ∈ (run a sz j z).event := by
  rw [run_eq]
  simp only [executable,indexed,Indexed.mark,Coherent.Synth.mark,Coherent.marks,
    Coherent.flagged,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

namespace Placement

def packBoard (p : Profile) (w u q l s n : ℕ) :=
  let tail := tailMap p s l
  let core := ((tail.left (raw (rowBits p))).left (pins p w u q)).left (addr (addressWidth p))
  let hw := core.left (scan p (2*(q+q)+2))
  ((hw.left (port p)).left (aux p u)).left (UniformGate.binary p n)

end Placement

def layoutBoard : PortMap Z (outputBit a j (caps:=caps)) (placeWidth a sz j) := by
  refine (Placement.packBoard p W U Q ℓ (WideRead.span p W Q S) N).resize ?_
  rw [placeWidth_eq]
  unfold indexedBits selectorBits boardBits hardwareBits
  dsimp only
  have e : portWidth p + WideRead.span p W Q S =
      WidePort.Sparse.wires (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
        (rowBits p) (Figure5LimitedEncoding.bits p) W Q k₀ := by
    unfold WidePort.Sparse.wires
    rw [← WidePort.Sparse.spare_bits p W k₀]
    exact BitSparse.Packed.exact_space p W Q (BitSparse.Packed.spare p W k₀)
  rw [← e]
  unfold Wide.extra
  rw [Nat.mul_comm p.secBytes 8]
  rw [show ∀ z : ℕ, 3*z = z+(z+z) from fun z => by omega]
  ac_rfl

def register : Z ↪ Register p (placeWidth a sz j+1) :=
  (layoutBoard a sz j).embed p (run a sz j z).initial

def indicator : Fin (placeWidth a sz j+1) := Fin.castAdd 1 (layoutBoard a sz j).signal

theorem register_start : initial p (placeWidth a sz j+1) =
    register a sz j z (run a sz j z).initial := (layoutBoard a sz j).start p _

theorem register_event (x : Z) :
    (register a sz j z x).2 (indicator a sz j) = true ↔ x ∈ (run a sz j z).event := by
  have h : outputBit a j (caps:=caps) (run a sz j z).initial = false :=
    Bool.eq_false_iff.mpr (fun e => start_clear a sz j z ((output_event a sz j z _).mp e))
  unfold register indicator
  rw [(layoutBoard a sz j).output p _ x h]
  exact output_event a sz j z x

theorem register_probe (c : Assembly.Cell p Z) (hc : c ∈ (run a sz j z).cells) (x : Z) :
    (register a sz j z x).2 (indicator a sz j) = true ↔ x ∈ c.ready := by
  rw [common_signal a sz j z c hc]
  exact register_event a sz j z x

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
