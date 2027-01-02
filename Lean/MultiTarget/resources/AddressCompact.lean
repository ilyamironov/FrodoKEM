import AddressAssembly
import AddressFramePrint
import SlimMonitor
import PublicRegister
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
set_option maxHeartbeats 210000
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

namespace Wired
open AddressWire
open Compact (placeWidth indicator register)
local notation "w₀" => placeWidth a sz j
local notation "monitor" => Slim.run a sz j z

def embed (x : Z) : AddressWire.Space p (w₀+1) :=
  (AddressWire.empty p,register a sz j z x)

theorem injective : Function.Injective (embed a sz j z) :=
  fun _ _ e => (register a sz j z).injective (congrArg Prod.snd e)

abbrev Plan := AddressWire.Synthesis (embed a sz j z) monitor

theorem transport (x : Plan a sz j z) (h : Tape p) (T : Table p) (f : Mode p w₀)
    (sim : ∀ {b} (y : Fragment (embed a sz j z) b),
      Along (embed a sz j z) (gate h T b) (gate h T (f y.code))) :
    SynthTransport.Rel h T (embed a sz j z) monitor
      (decoded f (Binary.emit (x.listing (indicator a sz j)))) := by
  have e : monitor = Compact.run a sz j z := (Slim.run_eq a sz j z).trans
    (Compact.run_eq a sz j z).symm
  refine x.ok h T f sim (indicator a sz j) ?_ ?_ ?_
  · rw [e,embed,← Compact.register_start]
  · rw [e]
    exact Compact.register_event a sz j z
  · rw [e]
    exact Compact.register_probe a sz j z

theorem seeded_transport (x : Plan a sz j z) {r : ℕ} (coin : Coins p r) (T : Table p) :
    SynthTransport.Rel (PrivateCoins.eval coin) T (embed a sz j z) monitor
      (decoded (seeded coin) (Binary.emit (x.listing (indicator a sz j)))) :=
  transport a sz j z x _ T _ (fun y => y.physical coin T)

variable (plan : ∀ i pkt, Plan a sz i pkt)
def listing (i : ℕ) (pkt : Packet p (users i) (caps i)) :=
  (plan i pkt).listing (indicator a sz i)

abbrev Printers := Binary.Printers (MatrixOracle.Packed.PacketBits p users caps)
  (listing a sz plan)

variable (m : Printers a sz plan)

def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) :=
  let pkt := (data,MatrixOracle.registered A data.keys)
  decoded (w:=w₀) (p:=p) AddressWire.run
    (m.uniform.machine.run j (MatrixOracle.serial true pkt) (m.uniform.time j)).output

/-- Every invocation of the public printer uses the original packet.
The common signal, start state and transport for all reverse visits
follow from the layout and the synthesis of each forward block. -/
theorem corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz j plan m) := by
  intro x
  refine Coherent.Synth.Read.refines_of_tape cx ok a j cap k₀ le_rfl (base x) _ ?_
  intro data h T t coin he ha
  let pkt := (data,MatrixOracle.registered (ofBase p (base x)) data.keys)
  refine ⟨embed a sz j pkt ∘ (fun y : P => (initial p N,zero p U,clear p,y)),?_,?_⟩
  · exact fun _ _ eq => congrArg (fun i : Z => i.2.2.2) (injective a sz j pkt eq)
  · have original := script_ok a j cap pkt coin h T he ha
    rw [← Slim.run_eq a sz j pkt] at original
    have rel := transport a sz j pkt (plan j pkt) h T AddressWire.run (fun y => y.logical h T)
    unfold build
    dsimp only
    have printed := (m.uniform.generates j pkt).2
    change (m.uniform.machine.run j (MatrixOracle.serial true pkt) _).output = _ at printed
    rw [printed,listing]
    have full := rel_chain original rel
    exact full

end Wired
end
end Frodo.Security.SeedOnly.UniformGate.Free
