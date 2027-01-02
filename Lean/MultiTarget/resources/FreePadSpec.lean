import SynthMachine
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize)
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k l : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "J" => Coherent.Space p W Q k ℓ
local notation "P" => Hardware p W U Q k ℓ
local notation "C" => SynthScan.Scratch p (2*(Q+Q)+2)
local notation "D" => Val (addressWidth p) → Bool
local notation "emb" => place (p:=p) (u:=U) W Q k ℓ
local notation "mp" => place_inj (p:=p) (u:=U) W Q k ℓ

/-- Every instruction uses the same public history capacity, even on
inputs with exhausted challenges or short branches. -/
def paddedIssue (A : Pass) (i : ℕ) : Shared.Circuit p (Hardware p W U Q k l) :=
  indexed cx ok a j cap z coin k l hk le_rfl A i

def paddedBlock (A : Pass) :=
  series (paddedIssue cx ok a j cap z coin k l hk A) (4*Q)

def paddedCells (i : Fin (Q+Q)) : Assembly.Cell p P :=
  ⟨.block (paddedBlock cx ok a j cap z coin k ℓ hk (.pre i.val)),
   .block (inspect a j cap z coin k (some i.val)),
   .block (paddedBlock cx ok a j cap z coin k ℓ hk (.post i.val)),mark p W U cap Q k⟩

/-- The coefficient vector is an explicit parameter of the shared-table
implementation. The script never receives the expansion table. -/
def paddedScript : Assembly.Script p P where
  initial := emb (blank F₀ p W Q k ℓ)
  boot := .block (.seq (initCircuit p W U Q k ℓ) (paddedBlock cx ok a j cap z coin k ℓ hk .boot))
  cells := List.ofFn (paddedCells cx ok a j cap z coin k hk)
  decide := .block (inspect a j cap z coin k none)
  event := mark p W U cap Q k

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
