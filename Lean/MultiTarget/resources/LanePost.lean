import LaneClean
import LaneSave

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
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
local notation "lane" => fun i => (some (Pulse.Code.lanePost,i) : O)

open Figure5LimitedEncoding (bits)
local notation "plan" => layout a sz
local notation "pins" => layout_val a sz
local notation "writer" => printer a sz plan pins
local notation "xs" => Engine.code (wrapped a sz plan pins) j z
local notation "D" => placeWidth a sz j
variable {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin

/-- The forward and reverse gates implement this lane without any residual
    workspace. All other valid instruction tags are fixed. -/
def Correct (V R : Unitary reg) : Prop :=
  Implements a sz j z h T .lanePost V ∧
  ∀ i, i ≤ 4*Q → CleanRun cost₀ (4*Q) (lanePoint a sz j z i) (op (lane i)) V R

def Realizes (ops : List (AddressWire.Instr p (D+1))) : Prop :=
  Correct a sz j z h T (Assembly.gate h T (AddressWire.run ops))
    (Assembly.gate h T (AddressWire.run (AddressWire.dagger ops))) ∧
  Correct a sz j z ht T ((AddressWire.compile coin ops).run T)
    ((AddressWire.compile coin (AddressWire.dagger ops)).run T)

theorem realizes : Realizes a sz j z h T coin xs :=
  ⟨⟨(verified a sz).ideal j z h T,clean_ideal a sz j z h T⟩,
    ⟨(verified a sz).physical j z coin T,clean_seeded a sz j z T coin⟩⟩

/-- One parsed listing, both executions, exact private and public query counts,
    physical time and storage for every prefix of the uniform printing run. -/
theorem certificate :
    let machine := writer
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = AddressWire.Binary.encode xs ∧
    AddressWire.Binary.parse p D raw = some xs ∧
    Realizes a sz j z h T coin xs ∧
    (AddressWire.run xs).calls = 4 ∧ (AddressWire.compile coin xs).queries = 0 ∧
    (xs).length ≤ gateCap a j ∧ AddressWire.charge t xs ≤ runTime a j t ∧
    Storage.bits reg ≤ Low.registerCap a sz j ∧
    machine.machine.states + machine.time j + Shadow.setup p t +
      AddressWire.bill t xs ≤ totalTime a sz plan pins j t ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length + Storage.bits reg +
      (Storage.bits (Coins p t) + ((bits p)^3+1) + Horner.scratch p (2*t)) ≤
        totalSpace a sz plan pins j t := by
  obtain ⟨done,out,parsed,time,cap,space⟩ := budget a sz plan pins j z t
  obtain ⟨len,cost⟩ := physical a sz plan pins j z t
  obtain ⟨calls,queries⟩ := queries a sz plan pins j z coin
  exact ⟨done,out,parsed,realizes a sz j z h T coin,calls,queries,len,cost,
    lane_qubits p D 0,time,cap,space⟩

theorem parsed_correct (ops : List (AddressWire.Instr p (D+1)))
    (ok : AddressWire.Binary.parse p D
      ((writer).machine.run j (serial true z) ((writer).time j)).output = some ops) :
    ops = xs ∧ Realizes a sz j z h T coin ops := by
  have eq := Option.some.inj (ok.symm.trans (budget a sz plan pins j z t).2.2.1)
  subst ops
  exact ⟨rfl,realizes a sz j z h T coin⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
