import SynthMonitor
import SynthDistribution
import MonitorWork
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
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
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

def cells (i : Fin (Q+Q)) : Assembly.Cell p P :=
  ⟨.block (blockFor cx ok a j cap z coin k ℓ hk (.pre i.val)),
   .block (inspect a j cap z coin k (some i.val)),
   .block (blockFor cx ok a j cap z coin k ℓ hk (.post i.val)),mark p W U cap Q k⟩

/-- The coefficient vector is an explicit parameter of the shared-table
implementation. The script never receives the expansion table. -/
def script : Assembly.Script p P where
  initial := emb (blank F₀ p W Q k ℓ)
  boot := .block (.seq (initCircuit p W U Q k ℓ) (blockFor cx ok a j cap z coin k ℓ hk .boot))
  cells := List.ofFn (cells cx ok a j cap z coin k hk)
  decide := .block (inspect a j cap z coin k none)
  event := mark p W U cap Q k

local notation "program" => script cx ok a j cap z coin k hk

def machine : Shared.Monitor p (Assembly.Joint (Q+Q) P) :=
  ((program).compile (Q+Q)).atTape (fun _ => Stage.blank p)

theorem machine_once :
    Hybrid.win ((machine cx ok a j cap z coin k hk).output T .once) =
      score cx ok a j cap z coin T k hk .once := by
  have length : (program).cells.length = Q+Q := List.length_ofFn
  rw [machine,Assembly.Script.run _ _ _ length,Assembly.Script.layers]
  simp only [script,List.map_ofFn]
  rfl

/-- Distributional equality, including the randomized amplification
index. Both the table and the coefficient vector are universally quantified. -/
theorem public_output (base : Ietf.Primitives) (data : Wire.PublicData p U cap) (mode : Public.Mode) :
    (machine cx ok a j cap (data,MatrixOracle.registered (ofBase p base) data.keys)
      coin k hk).output T mode =
    publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode := by
  have ok₀ := (machine_once cx ok a j cap
    (data,MatrixOracle.registered (ofBase p base) data.keys) coin T k hk).trans
      (public_score cx ok a j cap coin T k hk base data .once)
  exact Shared.same_distribution base (a.strategy j) Q Q Q (a.fit j) _ T
    (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode ok₀

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
