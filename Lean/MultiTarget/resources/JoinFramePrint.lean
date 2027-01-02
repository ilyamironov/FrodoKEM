import JoinFrame
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Frame
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open PublicGen MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open AddressWire.Factory (Block Core Stream Image)
open AddressWire.Binary.Framing (Symbol payloadWord)
open AddressWire (Instr)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Stack (bindReg under)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
local notation "size" => placeWidth a sz
local notation "Q" => a.uniform.time
attribute [local irreducible] placeWidth


variable {d : ℕ} {v : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}

/-- One pair of selector traversals. Each direction has its own payload
    delimiter. The shared middle program is printed separately. -/
def pairScript : Script In 3 (fun i z r => pairWord (pair a sz i z r)) :=
  (AddressWire.Binary.Framing.block (Machine.aroundPrint a sz false)).append
    (AddressWire.Binary.Framing.block (Machine.aroundPrint a sz true))

/-- The three selector registers are the tick, the probe and the mode.
    All enclosing loop registers are restored after each pair. -/
def tickScript (mode : ℕ) (probe : Counter In d v) :
    Script In (d+2) (fun i z r =>
      pairWord (pair a sz i z [atReg 1 r,v i z r.tail.tail,mode])) := by
  let inner := under (pairScript a sz) (d+2)
  let inner' : Script In (d+2+1+1+1) _ := by
    rw [show d+2+1+1+1 = 3+(d+2) by omega]
    exact inner
  let j := Counter.reg (input:=In) (d:=d+2+1+1) ⟨3,by omega⟩
  exact (bindReg (Counter.const mode)
    (bindReg probe.weaken.weaken.weaken (bindReg j inner'))).congr (by intros;rfl)

def phaseScript (mode : ℕ) (probe : Counter In d v) :
    Script In d (fun i z r => phaseWord (phase a sz i z mode (v i z r))) :=
  (Script.each (Counter.unary a.boundGen 4)
    (g:=fun i z r j => pairWord (pair a sz i z [j,v i z r,mode]))
    (tickScript a sz mode probe) (by intros;rfl)).congr (by
      intro i z r _
      rw [phaseWord,phase,List.flatMap_def,List.map_ofFn]
      rfl)

def rowScript : Script In 2 (fun i z r => rowWord (row a sz i z (atReg 1 r))) :=
  let pos := Counter.reg (input:=In) (d:=2) ⟨1,by decide⟩
  ((phaseScript a sz 1 pos).append
    (AddressWire.Binary.Framing.block (Machine.detector a sz true pos))).append
      (phaseScript a sz 2 pos)

def rowsScript : Script In 0 (fun i z _ => (panel a sz i z).probes.flatMap rowWord) :=
  let count : Counter In 0 (fun i _ _ => Q i + Q i) :=
    (Counter.unary a.boundGen 2).congr (by intros;exact two_mul _)
  (Script.each count (g:=fun i z _ j => rowWord (row a sz i z j))
    (rowScript a sz) (by intros;rfl)).congr (by
      intro i z r _
      change _ = (List.ofFn fun j : Fin (Q i + Q i) => row a sz i z j.val).flatMap rowWord
      rw [List.flatMap_def,List.map_ofFn]
      rfl)

/-- A single output stream containing the unary clock and signal,
    initialization, all phase traversals, probes and terminal detector. -/
def script : Script In 0 (fun i z _ => word a sz i z) :=
  let q : Counter In 0 (fun i _ _ => Q i) :=
    (Counter.unary a.boundGen 1).congr (by intros;exact one_mul _)
  let lamp : Counter In 0 (fun i _ _ => (indicator a sz i).val) :=
    (Counter.unary ((Wired.offsetExpr p).gen X).generate 1).congr
      (by intro i z r _;rw [one_mul,Wired.offset_eq])
  (((((AddressWire.Binary.Framing.number q).append
    (AddressWire.Binary.Framing.number lamp)).append
    (AddressWire.Binary.Framing.block (Routing.initPrint a sz))).append
    (phaseScript a sz 0 (Counter.const 0))).append (rowsScript a sz)).append
    (AddressWire.Binary.Framing.block (Machine.detector a sz false (Counter.const 0)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Frame
