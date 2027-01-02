import SelectIdle
import SelectWriteActive
import SelectDecode

/-! Specialize the common-register instruction to each oracle implementation.
Correctness here includes identity on idle and all other live columns. -/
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
set_option maxHeartbeats 530000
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

local notation "ext₀" => (bank₀,clear p,clear p)
local notation "record" => SelectWrite.code a sz j
local notation "gate₀" => Assembly.gate ht T
local notation "ideal" => program a sz j z AddressWire.run
local notation "physical" => program a sz j z (AddressWire.seeded coin)

theorem write_ideal : WriteOK a sz j z T AddressWire.run coin := by
  intro v x _ user ct idx hit enc
  obtain ⟨hflags,hpick,_⟩ := retain a j z T coin v x
  unfold marked
  rw [hflags,hpick,hit]
  have step := SelectWrite.active a sz j z ext₀ (hits v blankRow x)
    (value (cx).encode (choice (some (.select user ct,idx)) x)) v coin T user ct idx x enc rfl
  exact step

theorem run_mode (good : Ports a sz j z ht T mode)
    (eq : gate₀ (mode record) = gate₀ (AddressWire.run record)) :
    Correct a sz j z ht T (gate₀ (program a sz j z mode)) := by
  apply execute a sz j z T mode coin good
  · unfold WriteOK
    rw [eq]
    exact write_ideal a sz j z T coin
  · unfold OffWrite
    rw [eq]
    exact off_ideal a sz j z T coin

/-- No restriction on the private tape. No randomness or collision
assumption on either table. -/
theorem ideal_correct :
    Correct a sz j z h T (Assembly.gate h T ideal) := by
  obtain ⟨t',c,rfl,_⟩ := PrivateCoins.realizes_all h
  exact run_mode a sz j z T _ c (ideal_ports a sz j z _ T) rfl

/-- Each fixed coefficient vector works, including a vector of length zero.
The auxiliary private tape supplied to the gate evaluator is immaterial. -/
theorem seeded_correct :
    Correct a sz j z ht T (Assembly.gate h T physical) := by
  rw [seeded_gate a sz j z coin h T]
  exact run_mode a sz j z T _ coin (seeded_ports a sz j z T coin)
    (SelectWrite.seeded a sz j coin T)

def printed (raw : List Bool) (oracle : Tape p) : Prop :=
  ∃ V : Program p reg, read a sz j z mode raw = some (V,2*U+8*Q+7) ∧
    Correct a sz j z oracle T (Assembly.gate h T V)

/-- A single public schedule works both ways. It need not know the pass,
the tick index, the selected operands or the coins. -/
theorem printed_correct :
    let m := Free.SelectSchedule.printer a sz
    let raw := (m.machine.run j (serial true z) (m.time j)).output
    raw.length = 3*(2*U+8*Q+7) ∧
    printed a sz j z h T AddressWire.run raw h ∧
    printed a sz j z h T (AddressWire.seeded coin) raw ht := by
  exact ⟨(Free.SelectSchedule.printed a sz j z).2.1,
    ⟨_,from_printer a sz j z _,ideal_correct a sz j z h T⟩,
    ⟨_,from_printer a sz j z _,seeded_correct a sz j z h T coin⟩⟩

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free
