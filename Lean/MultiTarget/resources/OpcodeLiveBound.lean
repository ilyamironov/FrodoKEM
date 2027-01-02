import OpcodeLiveColumn

/-! A live column remains inside the extra occupancy slot after the
entire decoded operation, including the held-slot read. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.OpcodeLive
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
set_option maxHeartbeats 850000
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


local notation "v₀" => Stage.context z h T
local notation "g₀" => Prod.fst (Wire.splitTape p h)
local notation "b₀" => Stage.blank p
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "reader" => fun A i x => Pulse.run v₀ W ops A i (tags (2*Q) x)
local notation "op" => Coherent.output (w:=W) v₀ T g₀ b₀ (2*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o => link₀ (opv o)

local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "J" => Coherent.Space p W Q k₀ ℓ
local notation "D" => Val (addressWidth p) → Bool
local notation "X" => SynthScan.Scratch p M
local notation "B" => 2*(Q+Q)+1
local notation "alg" => Free.prefixGate cx W Q k₀ ℓ (d:=2*Q) le_rfl z ok le_rfl
local notation "emb" => fun x => Route.pad a sz j (Wired.embed a sz j z (initial p N,x))
local notation "brd" => fun x => Route.pad a sz j (Detector.link a sz j z x)
local notation "ins" => Coherent.Synth.place (p:=p) (u:=U) W Q k₀ ℓ


theorem valid_word (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q) (x : actual)
    (o : O) (hit : dec (bits A i x) = o) : dec (opv o) = o := by
  rw [instruction_eq a j z h T x A i ha hi,Pulse.Payload.tick _ _ _ _ _ _ hi.le] at hit
  rw [← hit,Pulse.Payload.tick _ _ _ _ _ _ hi.le]

theorem bound (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (x : actual) (hx : live₀ A i x) (o : O) (hit : dec (bits A i x) = o) :
    SparseDB.Within cost₀ B (op o (EuclideanSpace.single (height x) 1)) := by
  rw [instruction_eq a j z h T x A i ha hi,Pulse.Payload.tick _ _ _ _ _ _ hi.le] at hit
  have fit := Coherent.source_fits a j _ z h T Ietf.fipsPrimitives
  have inj : Function.Injective height := Coherent.Synth.padUnique Z (R).fits
  have along := Routed.Joint.Switch.pad_tick Z (R).tree fit (R).fits A i
  have same := (fixed a j z h T A i (height x)).1
  dsimp only at same
  rw [hit] at same
  rw [← same]
  refine within_along height inj ((tick₀ A i).eval Z)
    ((Control.Structural.tick (R).tree (2*Q) A i).eval Z) along x cost₀ B ?_
  intro y nz
  have valid := BitSparse.valid a j (caps j) z h T
  have next := Control.Structural.tick_live (SparseDB.right SparseDB.weight) Z (R).tree
    (2*(Q+Q)) (R).height A i valid x hx y nz
  exact (Coherent.Synth.padCost (R).fits y).trans_le
    (BitSparse.occupancy (R).tree A (i+1) next)
end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.OpcodeLive
