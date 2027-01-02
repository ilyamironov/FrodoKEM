import SynthBasis
import SynthReadResult
import SynthTransportBasis
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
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
open SynthReader.Selector (Phase pass)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Physical.HeaderGate (Along)
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "stage" => Routed.Joint.programs a j cap z (fun _ => Stage.blank p) (dummy p)
local notation "n₀" => Routed.Joint.Run.height stage
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q n₀
local notation "S₀" => Register p N
local notation "ι" => (fun x : P => (initial p N,x))
local notation "A" => S₀ × P
local notation "src" => script cx ok a j cap z coin k hk
local notation "blk" => whole cx ok a j cap z coin k hk
local notation "test" => SynthReader.Monitor.inspect a j cap z coin k
local notation "flag" => mark p W U cap Q k
local notation "read" => parsed cx ok a j cap z coin k hk
local notation "out" => monitorAt cx ok a j cap z coin k hk

open GHS5

theorem packed_columns (base : Ietf.Primitives) :
    let g := (splitTape p h₀).1
    let pk := z.1.keys
    let task := (a.strategy j T).play pk
    let wit := cfg (u:=U) base cap (Classical.arbitrary _,T,g)
    Columns (g ∘ pk) z.1.fallback (MatrixOracle.reencrypt z.2 pk g T) TwoMarks.pad
      (Wire.emit g (Parallel.compile task) (Hist.empty (limit:=cap)))
      ((a.strategy j T).initial pk) ((a.strategy j T).unit pk) (parallel_paired g task _)
      (parallel_bound wit task Q Q Q (a.fit j T pk)) z.1.salt (auxiliary coin z.1) z.1.body
      h₀ T z.1.candidate read := by
  intro g pk task wit
  have checked := (related cx ok a j cap z coin T k hk h₀).basis
    (fun _ _ h => congrArg Prod.snd h)
    (script_basis cx ok a j cap z coin T k hk base h₀)
  exact ⟨_,checked⟩

/-- Columns for the actual source controller and the registered public cache.
The coefficient vector remains an explicit input to the builder. -/
theorem columns (base : Ietf.Primitives) (data : Wire.PublicData p U cap) :
    let g := (splitTape p h₀).1
    let pk := data.keys
    let task := (a.strategy j T).play pk
    let wit := cfg (u:=U) base cap (Classical.arbitrary _,T,g)
    let enc := fun x => (pke p (primitives p base T)).encrypt (pk (digestOwner p (g ∘ pk) x))
    Columns (g ∘ pk) data.fallback enc TwoMarks.pad
      (Wire.emit g (Parallel.compile task) (Hist.empty (limit:=cap)))
      ((a.strategy j T).initial pk) ((a.strategy j T).unit pk) (parallel_paired g task _)
      (parallel_bound wit task Q Q Q (a.fit j T pk)) data.salt (auxiliary coin data) data.body
      h₀ T data.candidate (parsed cx ok a j cap
        (data,MatrixOracle.registered (ofBase p base) pk) coin k hk) := by
  have checked := packed_columns cx ok a j cap
    (data,MatrixOracle.registered (ofBase p base) data.keys) coin T k hk base
  dsimp only at checked
  rw [MatrixOracle.reencrypt_eq] at checked
  exact checked

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
