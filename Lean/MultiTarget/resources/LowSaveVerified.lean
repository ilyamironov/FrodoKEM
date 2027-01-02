import LowSaveMove
import LowSavePrint
import LowSwitch
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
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
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p

open Control.Structural Physical
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "padded" => Label p W (2*Q)
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Detector.link a sz j z (cleanAt v x)

variable (h : Tape p) (T : Table p)
local notation "v₀" => Stage.context z h T
local notation "g₀" => Prod.fst (Wire.splitTape p h)
local notation "b₀" => Stage.blank p
local notation "op" => Coherent.output (w:=W) v₀ T g₀ b₀ (2*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o => link₀ (opv o)
local notation "B" => 2*(Q+Q)+1

local notation "op₀" => fun r : ℕ => (some (Pulse.Code.saveReply,r) : O)
local notation "unit" => Assembly.gate h T (AddressWire.run (Save.code a sz j))
local notation "obj" => Coherent.storeReply v₀ T g₀ b₀ W (2*Q)
local notation "flags" => SynthScan.zero p (2*(Q+Q)+2)

theorem column (r : ℕ) (x : padded) :
    Moves unit (pt (op₀ r) x) (pt (op₀ r) (Save.update r x)) :=
  Save.active a sz j z (Free.zero p U) flags (fun _ => false) (opv (op₀ r)) h T r x rfl

theorem entry (r : ℕ) : Cell a sz j z h T unit (op₀ r) := by
  intro _ x hx y hy
  have move : unit (Loader.vector (pt (op₀ r) x)) = Loader.vector (pt (op₀ r) (Save.update r x)) :=
    (column a sz j z h T r x).column
  rw [move]
  have hy' : cost₀ (Save.update r x) ≤ B := ((obj r).preserve x).le.trans hx
  have eq : pt (op₀ r) y = pt (op₀ r) (Save.update r x) ↔ y = Save.update r x :=
    ⟨fun e => Route.OpcodeLive.faithful a sz j z (op₀ r) y (Save.update r x)
      (by omega) (by omega) (congrArg (Route.pad a sz j) e), congrArg (pt (op₀ r))⟩
  have inv : Function.Involutive (Save.update (p:=p) (q:=Q) (w:=W) r) :=
    SelectLive.save_twice (SynthField.baseWeight p W) (Physical.emptyEntry p W) BitRecord.response r (2*Q)
  have e : Save.update r y = x ↔ y = Save.update r x :=
    ⟨fun h' => (inv y).symm.trans (congrArg (Save.update r) h'),
      fun h' => (congrArg (Save.update r) h').trans (inv x)⟩
  have rhs : op (Coherent.Synth.skip (op₀ r)) (EuclideanSpace.single x 1) y =
      EuclideanSpace.single x (1:ℂ) (Save.update r y) := (obj r).row _ y
  rw [rhs]
  simp [Loader.vector,eq,e]

theorem off (o : O) (other : kind o ≠ some .saveReply) :
    Fixed a sz j z unit o := by
  intro _ x _
  have no : opv o (.inl 18) = false := by
    have h' := parity_tag Kind.saveReply o
    rw [decide_eq_false other] at h'
    simp only [tags,parity,Bool.xor_false] at h'
    exact h'
  exact Save.inactive a sz j z (Free.zero p U) flags (fun _ => false) (opv o) h T x no

theorem logical : Implements a sz j z h T .saveReply unit := by
  refine ⟨?_,off a sz j z h T⟩
  intro o ho
  rcases o with _|⟨c,r⟩
  · contradiction
  cases c with
  | saveReply => exact entry a sz j z h T r
  | _ => simp [kind] at ho

theorem verified : Verified a sz .saveReply (Save.engine a sz) := by
  constructor
  · exact fun i packet tape table => logical a sz i packet tape table
  · intro i packet t coin table
    change Implements a sz i packet _ table .saveReply
      ((AddressWire.compile coin (Save.code a sz i)).run table)
    rw [Save.seeded]
    exact logical a sz i packet _ table

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
