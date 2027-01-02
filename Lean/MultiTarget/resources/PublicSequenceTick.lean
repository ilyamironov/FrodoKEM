import PublicOpcodeRead
import PublicStackBind
import StreamOfFn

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

/-- One tick contributes its forward selector followed by its inverse. -/
def pair (i : ℕ) (z : Packet p (U i) (C i)) (mode probe j : ℕ) :=
  let xs := forward (W i) (2*Q i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys)
    (Selector.phaseAt [j,probe,mode]) j
  bits xs ++ bits (daggerBlock xs)

theorem pair_eq (i : ℕ) (z : Packet p (U i) (C i)) (mode probe j : ℕ)
    (b : Phase (Q i)) (e : Selector.phaseAt [j,probe,mode] = SynthReader.Selector.pass b) (hj : j < 4*Q i) :
    pair a i z mode probe j =
      Selector.print a sz false i (MatrixOracle.serial true z) (b,⟨j,hj⟩) ++
      Selector.print a sz true i (MatrixOracle.serial true z) (b,⟨j,hj⟩) := by
  rw [Selector.print_eq,Selector.print_eq,pair,e]
  rfl

def step (mode : ℕ) (probe : Counter In d v) :
    Script In (d+2) (fun i z r => pair a i z mode (v i z r.tail.tail) (atReg 1 r)) := by
  let m := Selector.stream a sz (Selector.complete a sz)
  let prog := ((m false).append (m true))
  let inner := (under prog (d+2))
  let inner' : Script In (d+2+1+1+1) _ := by
    rw [show d+2+1+1+1 = 3+(d+2) by omega]
    exact inner
  let j := Counter.reg (input:=In) (d:=d+2+1+1) ⟨3,by omega⟩
  exact (bindReg (Counter.const mode)
    (bindReg probe.weaken.weaken.weaken (bindReg j inner'))).congr (by intros;rfl)

def sweep (i : ℕ) (z : Packet p (U i) (C i)) (mode probe : ℕ) :=
  (List.ofFn fun j : Fin (4*Q i) => pair a i z mode probe j.val).flatten

def loop (mode : ℕ) (probe : Counter In d v) :
    Script In d (fun i z r => sweep a i z mode (v i z r)) :=
  Script.each (Counter.unary a.boundGen 4) (g:=fun i z r => pair a i z mode (v i z r))
    (step a sz mode probe) (by intros;rfl)

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
