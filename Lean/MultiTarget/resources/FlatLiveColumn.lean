import SpreadReach
import SelectLinear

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

variable (h : Tape p) (T : Table p)
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "Z" => Physical.emptyEntry p W
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "height" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "load" => fun A i x => Route.pad a sz j (loaded a sz j z h T A i x)
local notation "bits" => instruction a j z h T
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

/-- The physical program executes the source tick on the selected
    columns, with the same common register encoding on both sides. -/
def ExecutesSelect (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ),
    dec (bits A i x) = some (.select user ct,idx) →
    V (Loader.vector (load A i x)) =
      sumState (load A i) ((tick₀ A i).eval Z (EuclideanSpace.single x 1))

/-- Non-selection columns are fixed, including a tick with no instruction. -/
def Disabled (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    (∀ user ct idx, dec (bits A i x) ≠ some (.select user ct,idx)) →
    V (Loader.vector (load A i x)) = Loader.vector (load A i x)

def Correct (V : Unitary reg) : Prop :=
  ExecutesSelect a sz j z h T V ∧ Disabled a sz j z h T V

def CleanPair (V : Unitary reg) : Prop :=
  ∀ (v : F) (x : padded), cost₀ x ≤ 2*(Q+Q)+1 →
    ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ), dec v = some (.select user ct,idx) →
    v = opv (some (.select user ct,idx)) →
    let y := SelectScan.effect W h T z (dec v) x
    Moves V (link₀ v x) (link₀ v y) ∧ Moves V (link₀ v y) (link₀ v x)

open private SelectScan.split_action from SelectLinear

/-- Coherent execution for a live input with arbitrary amplitudes,
    including superpositions of distinct opcodes and history indices. -/
theorem Correct.superposition {V : Unitary reg} (ok : Correct a sz j z h T V)
    (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    V (sumState (load A i) v) = sumState (load A i)
      ((tick₀ A i).eval Z (SelectScan.part (SelectScan.selected a j z h T A i) v) +
       SelectScan.part (fun x => ¬ SelectScan.selected a j z h T A i x) v) := by
  apply SelectScan.split_action
  · rintro x hx ⟨user,ct,idx,hit⟩
    exact ok.1 A ha i hi x (hv x hx) user ct idx hit
  · intro x hx miss
    exact ok.2 A ha i hi x (hv x hx) (fun user ct idx hit => miss ⟨user,ct,idx,hit⟩)

open private SelectLive.inactive_bit from SelectDisabled

theorem disabled_of_moves (V : Unitary reg)
    (proof : ∀ (v : F) (x : padded), cost₀ x ≤ 2*(Q+Q)+1 → v (.inl 15) = false →
      Moves V (link₀ v x) (link₀ v x)) :
    Disabled a sz j z h T V := by
  intro A ha i hi x hx miss
  have price : cost₀ (height x) ≤ 2*(Q+Q)+1 :=
    (Coherent.Synth.padCost (R).fits x).trans_le (BitSparse.occupancy (R).tree A i hx)
  have no : bits A i x (.inl 15) = false := by
    rw [instruction_eq a j z h T x A i ha hi] at miss ⊢
    apply SelectLive.inactive_bit
    intro user ct idx
    have bad := miss user ct idx
    rw [Pulse.Payload.tick _ _ _ _ _ _ hi.le] at bad
    exact bad
  dsimp only
  rw [SelectLive.loaded_clean a sz j z h T A i x]
  exact (proof (bits A i x) (height x) price no).column


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
