import PublicGenCost
import SynthReaderMonitor
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


/-! The gate word for initialization is independent of the packet and
of the register width. Run its printer on the public input and decode
at the width used by the shared monitor. -/
namespace Startup
open Source.Adaptive.Readout QuantumChallengeCell Control.Structural
open BitSparse.Packed (reserveSize)
open Coherent.Synth (Hardware hold dummy)
open SynthReader (cap charge recover tokens)
open Structural.Control StructPort.Route
variable {p : Profile} {u c : ℕ}

local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

/-- The binary decoder consumes only the output of the startup printer. -/
def decoded (p : Profile) (n i : ℕ) (raw : List Bool) :=
  let f := SynthReader.Fixed.emit (SynthReader.Startup.code p)
  let g := cap p (Wide.span p n+1) (portWidth p)
  recover p (Wide.span p n+1) g (f.machine.run i raw (f.time i)).output

theorem decoded_eq (n i : ℕ) (z : Packet p u c) :
    decoded p n i (MatrixOracle.serial true z) = (SynthReader.Startup.batch p n).read 0 := by
  rw [SynthReader.Batch.correct]
  exact SynthReader.Startup.from_packet (fun _ => u) (fun _ => c) (fun _ => n) i z

def read (p : Profile) (n l i : ℕ) (raw : List Bool) (h : Tape p) (T : Table p) :
    Option (Unitary (Wide.Common.Space p n l)) :=
  (decoded p n i raw).map (fun r => QuantumChallengeCell.act fun _ => Assembly.gate h T r.1)

theorem read_eq (n l i : ℕ) (z : Packet p u c) (h : Tape p) (T : Table p) :
    read p n l i (MatrixOracle.serial true z) h T = SynthReader.Startup.read p n l h T := by
  rw [read,decoded_eq]
  rfl

def init (p : Profile) (w u q k l i : ℕ) (raw : List Bool) :
    Option (Shared.Circuit p (Hardware p w u q k l)) :=
  (read p (WideRead.span p w q (reserveSize p w q k)) l i raw
    (fun _ => Stage.blank p) (dummy p)).map (fun V => .fixed (hold p w u q k l V))

theorem init_eq (w q k l i : ℕ) (z : Packet p u c) :
    init p w u q k l i (MatrixOracle.serial true z) = SynthReader.Monitor.initCircuit p w u q k l := by
  rw [init,read_eq]
  rfl

theorem correct (w q k l i : ℕ) (z : Packet p u c) :
    init p w u q k l i (MatrixOracle.serial true z) = some (Coherent.Synth.initCircuit p w u q k l) :=
  (init_eq w q k l i z).trans (SynthReader.Monitor.initCircuit_eq ..)

variable (x : Input)

def span (i : ℕ) := WideRead.span x.p (x.w i) (x.q i) (Expr.K x i)
def width (i : ℕ) := Wide.span x.p (span x i)
def budget (i : ℕ) := cap x.p (width x i+1) (portWidth x.p)

def printer := SynthReader.Startup.printer x.p x.u x.c (span x)

def time (i : ℕ) :=
  let g := budget x i
  (g+1) + g * (4 * slot x.p (width x i) g) + (portWidth x.p+1)

/-- Printer configuration, emitted binary, parser slots and active wires.
The passive registers of the monitor are shared throughout execution. -/
def space (i : ℕ) :=
  let g := budget x i
  (g+1+1) + 3 * (i+Loader.input x i+3+2*(g+1)) + (symbolWidth Bool+1)*(g+1) +
    g * slot x.p (width x i) g + (portWidth x.p + (width x i+1))

theorem charged (i t : ℕ) (z : Packet x.p (x.u i) (x.c i)) :
    let f := printer x
    let xs := Wide.setPort x.p (span x i)
    let g := budget x i
    f.time i + charge xs g + blockPhysical t xs ≤ time x i ∧
      ∀ j ≤ f.time i, (f.machine.run i (MatrixOracle.serial true z) j).space +
        (tokens xs).length * slot x.p (width x i) g +
        (portWidth x.p + (width x i+1)) ≤ space x i := by
  intro f xs g
  obtain ⟨ht,hs⟩ := SynthReader.Startup.packet_space x.u x.c (span x) i z
  exact ⟨Nat.add_le_add ht (SynthReader.Startup.primitive_bound x.p (span x i) t).1,
    fun j hj => Nat.add_le_add_right (hs j hj) _⟩

theorem no_queries (i : ℕ) : (block (Wide.setPort x.p (span x i))).calls = 0 :=
  (SynthReader.Startup.primitive_bound x.p (span x i) 0).2

variable {N : ℕ → ℕ} {X : ℕ → Input}

theorem polynomial (h : Stable N X) :
    (Poly fun i => time (X i) (N i)) ∧ (Poly fun i => space (X i) (N i)) ∧
    (Poly fun i => budget (X i) (N i)) := by
  have hp : Poly fun i => portWidth (X i).p := Param.port.poly h
  have n : Poly fun i => span (X i) (N i) := by
    simp_rw [span,← Expr.span_eq]
    exact (Expr.span.good h).value
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have widthP : Poly fun i => width (X i) (N i)+1 := ((hp.add n).add (hp.add two)).add one
  have g : Poly fun i => budget (X i) (N i) :=
    SynthReader.cap_poly (P:=fun i => (X i).p) widthP hp hp
  have s := ((((Poly.const 23).add (two.mul hp)).add (three.mul widthP)).add
    (Poly.const 5)).add (g.add one)
  have head := ((h.users.index.add (Loader.input_poly h)).add three).add (two.mul (g.add one))
  have mem := (((g.add one).add one).add (three.mul head)).add
    ((Poly.const (symbolWidth Bool+1)).mul (g.add one))
  exact ⟨((g.add one).add (g.mul ((Poly.const 4).mul s))).add (hp.add one),
    (mem.add (g.mul s)).add (hp.add widthP),g⟩

end Startup
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
