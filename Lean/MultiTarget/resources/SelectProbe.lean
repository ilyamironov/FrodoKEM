import SelectBank
import SelectRow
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

/-- Includes the borrowed ports and bank, the results of all row tests,
and the selected value. This is the input to the history transposition. -/
def marked (v : F) (x : padded) : reg :=
  e₀ (clear p,bank₀,(hits v blankRow x,
    value (cx).encode (choice (dec v) x),v,blankRow,(tab).label x))

def prepare : Program p reg :=
  .seq (fetchAll a sz j z mode (List.finRange U)) (forward a sz j z mode)

theorem prepared_along (good : Ports a sz j z ht T mode) :
    Along (fun x : P => e₀ (clear p,bank₀,x))
      ((Coherent.Synth.probe cx W Q k₀ ℓ coin z).run T)
      (Assembly.gate ht T (forward a sz j z mode)) := by
  have he := forward_along a sz j z ht T mode good bank₀
  unfold flags at he
  rw [Free.uncode_digest] at he
  exact he

theorem reach (good : Ports a sz j z ht T mode) (v : F) (x : padded)
    (hx : Physical.cost p W (2*Q) x ≤ 2*(Q+Q)+1) :
    Moves (Assembly.gate ht T (prepare a sz j z mode))
      (Detector.link a sz j z (cleanAt v x)) (marked a sz j z T coin v x) := by
  have select : Moves ((Coherent.Synth.probe cx W Q k₀ ℓ coin z).run T) (cleanAt v x)
      (hits v blankRow x,value (cx).encode (choice (dec v) x),v,blankRow,(tab).label x) := by
    intro ψ
    have ex := Coherent.Synth.probe_at cx W Q k₀ ℓ le_rfl coin T z ok ψ v blankRow
      (value (cx).encode (choice (dec v) x)) x hx
    simp only [Bool.xor_self] at ex
    exact ex
  exact (digests a sz j z ht T mode good _).next
    (select.along (prepared_along a sz j z T mode coin good))

/-- The word and hit bank that the reverse circuit needs are invariant
under the history change, including at multiple matching slots. -/
theorem retain (v : F) (x : padded) :
    (hits v blankRow (act₀ (dec v) x) = hits v blankRow x) ∧
    choice (dec v) (act₀ (dec v) x) = choice (dec v) x ∧
    Physical.cost p W (2*Q) (act₀ (dec v) x) = Physical.cost p W (2*Q) x :=
  ⟨Coherent.Synth.preserved cx W Q k₀ ℓ le_rfl coin T z ok _ _ _,
    Coherent.Synth.stable W coin T z _ _,Coherent.Synth.update_cost _ _ _ _ _ _⟩

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free
