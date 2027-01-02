import SelectProbe
import SelectWriteCommon
import SelectLive

/-! One forward digest pass and sparse probe, one elementary
controlled history operation, then the inverse of the whole preparation. -/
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
set_option maxHeartbeats 185000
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

namespace Compact.Machine.SelectScan
open Compact.Placement
open AddressWire.Install (Moves)
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2


local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "D" => Val (addressWidth p) → Bool
local notation "d" => placeWidth a sz j
local notation "reg" => AddressWire.Space p (d+1)
local notation "board" => Port p × Bank p U × P
local notation "anc" => (fun r : board => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "E" => addressRegister a sz j z
local notation "e₀" => packed a sz j z
local notation "op₀" => lift e₀ (packed_inj a sz j z)
variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (placeWidth a sz j))
variable (hp : Ports a sz j z h T mode)
open Coherent.Synth (operand bankRows)
open Physical
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "rs" => bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs
local notation "padded" => Label p W (2*Q)
local notation "tab" => Wide.Common.layout cx W Q S ℓ («d»:=2*Q) le_rfl
local notation "blankRow" => (fun _ : Fin (rowBits p) => false)
local notation "cleanAt" => clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl
variable {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "bank₀" => digest z ht
local notation "hits" => Coherent.Synth.liveFlags cx W Q k₀ ℓ («d»:=2*Q) le_rfl coin T z
local notation "choice" => Coherent.Synth.chosen coin T z
local notation "act₀" => Coherent.Synth.update W coin T z

def program : Program p reg :=
  let go := prepare a sz j z mode
  .seq go (.seq (mode (SelectWrite.code a sz j)) (.inverse go))

def WriteOK : Prop :=
  ∀ (v : F) (x : padded), Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1 →
    ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ), dec v = some (.select user ct,idx) →
    v = Pulse.Payload.encode (4*Q) (some (.select user ct,idx)) →
    Moves (Assembly.gate ht T (mode (SelectWrite.code a sz j)))
      (marked a sz j z T coin v x)
      (marked a sz j z T coin v (act₀ (dec v) x))

theorem cleanup (good : Ports a sz j z ht T mode) (wr : WriteOK a sz j z T mode coin)
    (v : F) (x : padded) (hx : Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1)
    (user : Fin U) (ct : Source.Cipher p) (idx : ℕ) (hit : dec v = some (.select user ct,idx))
    (enc : v = Pulse.Payload.encode (4*Q) (some (.select user ct,idx))) :
    Moves (Assembly.gate ht T (program a sz j z mode))
      (Detector.link a sz j z (cleanAt v x))
      (Detector.link a sz j z (cleanAt v (act₀ (dec v) x))) := by
  have start := reach a sz j z T mode coin good v x hx
  have price := (retain a j z T coin v x).2.2
  have undo := reach a sz j z T mode coin good v (act₀ (dec v) x) (price.le.trans hx)
  exact start.next ((wr v x hx user ct idx hit enc).next undo.reverse)

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free
