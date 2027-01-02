import SlimSelector
import SlimControl
import PublicDirectoryRead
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
namespace Slim
open Series (visit pair sweep test words lastTwo)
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
/-- The transition-restricted replay is used for both directions of every
tick and also in both kinds of detector. All emitted words are unchanged. -/
def step (mode : ℕ) (probe : Counter In d v) :
    Script In (d+2) (fun i z r => Series.pair a i z mode (v i z r.tail.tail) (atReg 1 r)) := by
  let m := emitSelector a sz (pendingRows a sz)
  let prog := ((m false).append (m true))
  let inner := (under prog (d+2))
  let inner' : Script In (d+2+1+1+1) _ := by
    rw [show d+2+1+1+1 = 3+(d+2) by omega]
    exact inner
  let j := Counter.reg (input:=In) (d:=d+2+1+1) ⟨3,by omega⟩
  exact (bindReg (Counter.const mode)
    (bindReg probe.weaken.weaken.weaken (bindReg j inner'))).congr (by intros;rfl)

def loop (mode : ℕ) (probe : Counter In d v) :
    Script In d (fun i z r => sweep a i z mode (v i z r)) :=
  Script.each (Counter.unary a.boundGen 4) (g:=fun i z r => Series.pair a i z mode (v i z r))
    (step a sz mode probe) (by intros;rfl)

def detector (probe : Bool) (pos : Counter In d v) :
    Script In d (fun i z r => test a sz i z (if probe then some (v i z r) else none)) := by
  let head := under (prepare a sz probe) d
  let body : Script In (d+1) _ := by
    rw [show d+1=1+d by omega]
    exact head
  let tail := (@lastTwo X hu hc).printer
  exact ((bindReg pos body).append (Script.lift tail)).congr (by intros;rfl)

def cell : Script In 2 (fun i z r => visit a sz i z (atReg 1 r)) :=
  let j := Counter.reg (input:=In) (d:=2) ⟨1,by decide⟩
  ((loop a sz 1 j).append (detector a sz true j)).append (loop a sz 2 j)

def probes : Script In 0 (fun i z _ =>
    (List.ofFn fun j : Fin (Q i+Q i) => visit a sz i z j.val).flatten) :=
  let count : Counter In 0 (fun i _ _ => Q i+Q i) :=
    (Counter.unary a.boundGen 2).congr (by intros; exact two_mul _)
  Script.each count (g:=fun i z _ => visit a sz i z)
    (cell a sz) (by intros;rfl)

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


def packets (i : ℕ) (raw : List Bool) :=
  let m := printer a sz
  (m.machine.run i raw (m.time i)).output

def table (i : ℕ) (raw : List Bool) (k : Series.Key (Q i)) :=
  Series.lookup k (Series.keys (Q i))
    (Split.split p (Series.keys (Q i)).length (packets a sz i raw))

variable (i : ℕ) (z : Packet p (U i) (C i))
theorem packets_eq :
    packets a sz i (MatrixOracle.serial true z) = Series.packets a sz i (MatrixOracle.serial true z) :=
  ((printer a sz).generates i z).2.trans ((Series.printer a sz).generates i z).2.symm

theorem table_eq : table a sz i (MatrixOracle.serial true z) = Series.bytes a sz i z := by
  rw [← Series.table_eq]
  funext k
  rw [table,Series.table,packets_eq]

end Slim
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
