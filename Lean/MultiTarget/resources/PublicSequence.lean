import PublicSequenceTick
import PublicSequenceDetector
import PublicStartup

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
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Series
open SynthReader (bits)
open SynthReader.Selector (forward Phase pass)
open Stack (bindReg under)
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
variable {d : ℕ} {v : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}
def visit (i : ℕ) (z : Packet p (U i) (C i)) (j : ℕ) :=
  sweep a i z 1 j ++ test a sz i z (some j) ++ sweep a i z 2 j

def cell : Script In 2 (fun i z r => visit a sz i z (atReg 1 r)) :=
  let j := Counter.reg (input:=In) (d:=2) ⟨1,by decide⟩
  ((loop a sz 1 j).append (detector a sz true j)).append (loop a sz 2 j)

def probes : Script In 0 (fun i z _ =>
    (List.ofFn fun j : Fin (Q i+Q i) => visit a sz i z j.val).flatten) :=
  let count : Counter In 0 (fun i _ _ => Q i+Q i) :=
    (Counter.unary a.boundGen 2).congr (by intros; exact two_mul _)
  Script.each count (g:=fun i z _ => visit a sz i z)
    (cell a sz) (by intros;rfl)

/-- Framed blocks in the order used to build the public script. -/
def words (i : ℕ) (z : Packet p (U i) (C i)) :=
  SynthReader.Startup.code p ++ sweep a i z 0 0 ++
    (List.ofFn fun j : Fin (Q i+Q i) => visit a sz i z j.val).flatten ++ test a sz i z none

def program : Script In 0 (fun i z _ => words a sz i z) :=
  let start := Script.fixed (input:=In) (d:=0) (SynthReader.Startup.code p)
  let boot := loop (d:=0) a sz 0 (Counter.const 0)
  let finish := detector (d:=0) a sz false (Counter.const 0)
  ((start.append boot).append (probes a sz)).append finish

def printer : Uniform In (words a sz) := (program a sz).uniform

theorem from_packet (i : ℕ) (z : Packet p (U i) (C i)) :
    let m := printer a sz
    m.machine.emits i (MatrixOracle.serial true z) (m.time i) (words a sz i z) ∧
    ∀ k ≤ m.time i, (m.machine.run i (MatrixOracle.serial true z) k).space ≤
      m.space i (Loader.input X i) := by
  exact ⟨(printer a sz).generates i z,fun _ hk =>
    (printer a sz).space_bound i z (serial_exact true z).le hk⟩

theorem polynomial :
    Poly (printer a sz).time ∧ Poly fun i => (printer a sz).space i (Loader.input X i) :=
  ⟨(printer a sz).polynomial,(printer a sz).space_poly (Loader.input_poly (fixed_input X))⟩

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
