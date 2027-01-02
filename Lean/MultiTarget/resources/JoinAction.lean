import JoinBody

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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


/-- Guarding on all clean select columns at the sparse occupancy bound is
    sufficient, even if the transposition overwrites an occupied row. -/
def Guard (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual,
    cost₀ (height x) ≤ 2*(Q+Q)+1 →
    ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ),
    dec (bits A i x) = some (.select user ct,idx) →
    V (Loader.vector (load A i x)) = Loader.vector (load A i x)

theorem FixesSelect.guard {V : Unitary reg} (off : FixesSelect a sz j z h T V) :
    Guard a sz j z h T V :=
  fun A ha i hi x _ => off A ha i hi x

theorem guard_of_moves {V : Unitary reg}
    (fix : ∀ (x : padded), cost₀ x ≤ 2*(Q+Q)+1 →
      ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ), idx ≤ 4*Q →
      let v := opv (some (.select user ct,idx))
      Moves V (link₀ v x) (link₀ v x)) :
    Guard a sz j z h T V := by
  intro A ha i hi x hx user ct idx hit
  obtain ⟨enc,small⟩ := SelectLive.canonical a j z h T A i x ha hi user ct idx hit
  dsimp only
  rw [SelectLive.loaded_clean a sz j z h T A i x,enc]
  exact (fix _ hx user ct idx small).column

open private SelectLive.sum_single from SelectLive

/-- A selected column remains a selection after execution. The new label
    has the original cost and carries the original instruction. -/
theorem select_output (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (x : actual) (user : Fin U) (ct : Source.Cipher p) (idx : ℕ)
    (hit : dec (bits A i x) = some (.select user ct,idx)) :
    ∃ y : actual, cost₀ (height y) = cost₀ (height x) ∧ bits A i y = bits A i x ∧
      sumState (load A i) ((tick₀ A i).eval Z (EuclideanSpace.single x 1)) =
        Loader.vector (load A i y) := by
  obtain ⟨t,c,rfl,_⟩ := PrivateCoins.realizes_all h
  obtain ⟨y,hy,same,out⟩ := SelectLive.column a sz j z c T A i user ct idx x ha hi hit
  refine ⟨y,?_,same,?_⟩
  · rw [hy,Coherent.Synth.update_cost]
  · rw [Flat.extend_sum (loaded a sz j z (PrivateCoins.eval c) T A i) (Route.pad a sz j),out]
    exact SelectLive.sum_single _ _

/-- The combined live-column contract is exactly the non-selection
    contract for a guarded suffix. This statement permits nonclassical
    source steps on all of the remaining columns. -/
theorem body_iff {P V : Unitary reg} (left : Flat.Correct a sz j z h T P)
    (off : Guard a sz j z h T V) :
    Body a sz j z h T (P.trans V) ↔ Remainder a sz j z h T V := by
  constructor
  · intro ok A ha i hi x hx miss
    have col := ok A ha i hi x hx
    rw [LinearIsometryEquiv.trans_apply,left.2 A ha i hi x hx miss] at col
    exact col
  · intro ok A ha i hi x hx
    rw [LinearIsometryEquiv.trans_apply]
    by_cases sel : SelectScan.selected a j z h T A i x
    · obtain ⟨user,ct,idx,hit⟩ := sel
      obtain ⟨y,price,same,out⟩ := select_output a sz j z h T A ha i hi x user ct idx hit
      rw [left.1 A ha i hi x hx user ct idx hit,out]
      apply off A ha i hi y _ user ct idx
      · rw [same,hit]
      · rw [price]
        exact (Coherent.Synth.padCost (R).fits x).trans_le (BitSparse.occupancy (R).tree A i hx)
    · have miss : ∀ user ct idx, dec (bits A i x) ≠ some (.select user ct,idx) :=
        fun u c n e => sel ⟨u,c,n,e⟩
      rw [left.2 A ha i hi x hx miss]
      exact ok A ha i hi x hx miss

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
