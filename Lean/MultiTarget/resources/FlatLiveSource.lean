import FlatLiveColumn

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

open private SelectScan.encode from SelectLinear
open private SelectLive.sum_single from SelectLive

/-- Padding the register after embedding a superposition agrees with
    padding its basis labels first. The maps may have collisions. -/
theorem extend_sum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J) (g : J → K) (v : State I) :
    sumState (fun x => g (f x)) v = sumState g (sumState f v) := by
  change _ = SelectScan.encode g (∑ x, v x • EuclideanSpace.single (f x) (1:ℂ))
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul]
  exact congrArg (v i • ·) (SelectLive.sum_single g (f i)).symm

variable {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "hR" => Routed.Joint.programs a j (caps j) z ht T
local notation "hpad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height hR) (2*Q)

/-- Transfer the flagged transposition back to the actual source depth,
    carrying the unchanged instruction pins and all cleared scratch. -/
theorem executes_at (V : Unitary reg) (step : CleanPair a sz j z ht T V) :
    ExecutesSelect a sz j z ht T V := by
  intro A ha i hi x hx user ct idx hit
  have price : cost₀ (hpad x) ≤ 2*(Q+Q)+1 :=
    (Coherent.Synth.padCost (hR).fits x).trans_le (BitSparse.occupancy (hR).tree A i hx)
  obtain ⟨enc,_⟩ := SelectLive.canonical a j z ht T A i x ha hi user ct idx hit
  obtain ⟨y,hy,same,out⟩ := SelectLive.column a sz j z coin T A i user ct idx x ha hi hit
  have mv := (step _ _ price user ct idx hit enc).1
  rw [SelectScan.to_update,hit,← hy] at mv
  dsimp only
  rw [extend_sum (loaded a sz j z ht T A i) (Route.pad a sz j),out]
  have eq := SelectLive.sum_single (Route.pad a sz j) (loaded a sz j z ht T A i y)
  change sumState _ (Loader.vector _) = _ at eq
  rw [eq,SelectLive.loaded_clean a sz j z ht T A i x,SelectLive.loaded_clean a sz j z ht T A i y,same]
  exact mv.column

theorem executes_of_clean (V : Unitary reg) (step : CleanPair a sz j z h T V) :
    ExecutesSelect a sz j z h T V := by
  obtain ⟨t,c,rfl,_⟩ := PrivateCoins.realizes_all h
  exact executes_at a sz j z T c V step

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
