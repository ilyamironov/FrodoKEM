import PublicCompact
import PublicLowerScript
import MatScheduleCost
import PublicGen
import FreeScriptIndexed
import FreeBody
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

namespace Compact
open PublicGen
/-- A driver fixes one common physical width at each input index.
Its primitive expansion, including its register map, may depend on the
public packet. There is no access to the tape or the oracle tables. -/
abbrev SpaceAt := Z

variable (width : ℕ → ℕ)
abbrev Driver (a : Source.Family p users widths) (caps width : ℕ → ℕ) :=
  ∀ i, Packet p (users i) (caps i) → Lower.Backend p (SpaceAt a i (caps:=caps)) (width i)

variable (drv : Driver a caps width)

def listing (i : ℕ) (pkt : Packet p (users i) (caps i)) :=
  (drv i pkt).listing (run a sz i pkt)

def tokens (i : ℕ) (pkt : Packet p (users i) (caps i)) :=
  Assembler.emit (listing a sz width drv i pkt)

structure Certificate where
  leaves : ∀ i pkt, (drv i pkt).Valid (run a sz i pkt)
  print : Uniform (MatrixOracle.Packed.PacketBits p users caps) (tokens a sz width drv)
  size : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (width n) true)
  clock : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (print.time n) true)

variable (cert : Certificate a sz width drv)

def schedule : MatrixOracle.Schedule p users caps width where
  readCache := true
  words := tokens a sz width drv
  uniform := cert.print
  widthGen := cert.size
  boundGen := cert.clock

/-- Conditional only on primitive placement and public printing. The
assembly proof discharges the adaptive replay and private-tape parts. -/
theorem physical {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Corresponds a (schedule a sz width drv cert) base j := by
  intro x
  refine Coherent.Synth.Read.refines_of_tape cx ok a j cap k₀ le_rfl (base x) _ ?_
  intro data h T t coin he ha
  let A := ofBase p (base x)
  let pkt := (data,MatrixOracle.registered A data.keys)
  let d := drv j pkt
  refine ⟨fun y : P => d.embed (initial p N,zero p U,clear p,y),?_,?_⟩
  · exact fun _ _ e => congrArg (fun i : Z => i.2.2.2) (d.embed.injective e)
  · rw [MatrixOracle.Schedule.build_eq]
    have rel := d.parsed h T _ (cert.leaves j pkt)
    have original := script_ok a j cap pkt coin h T he ha
    rw [← run_eq a sz j pkt] at original
    exact rel_chain original rel

theorem physical_preservation {X : Type} (base : X → Ietf.Primitives) :
    let s := schedule a sz width drv cert
    (∀ i, MatrixOracle.Corresponds a s base i) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (fun n => s.time n (UniformGate.probes a n) 0) ∧
      Poly (fun n => s.space n (UniformGate.probes a n) 0)) ∧
    (Poly (fun n => s.time n (UniformGate.probes a n) (logWindow (UniformGate.probes a n))) ∧
      Poly (fun n => s.space n (UniformGate.probes a n) (logWindow (UniformGate.probes a n)))) :=
  ⟨fun i => physical a sz i width drv cert base,MatrixOracle.preservation a _ sz⟩
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
