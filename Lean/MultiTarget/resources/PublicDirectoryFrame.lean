import PublicDirectoryWords
import PublicSplit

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
variable (i : ℕ) (z : Packet p (U i) (C i))
local notation "data" => bytes a sz i z

theorem valid (k : Key (Q i)) : Split.Good p (data k) := by
  cases k with
  | start =>
    exact ⟨_,Wide.setPort p 0,Nat.succ_pos _,(SynthReader.Startup.code_eq p 0).symm⟩
  | tick b j back =>
    exact ⟨_,_,SynthReader.Selector.positive p (W i) (U i) (C i) (Q i) (2*Q i),
      Selector.print_eq a sz back i z (b,j)⟩
  | prepare j =>
    exact ⟨_,Prepare.row a sz i z j,Nat.succ_pos _,Prepare.print_eq a sz (Prepare.script a sz) i z j⟩
  | address j => exact ⟨_,@Address.ops X hu i z,Nat.succ_pos _,rfl⟩
  | decision j => exact ⟨_,@Decision.ops X hu i z,Nat.succ_pos _,rfl⟩

theorem frames_valid : ∀ b ∈ (keys (Q i)).map data, Split.Good p b := by
  intro b h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  exact valid a sz i z k

def packets (i : ℕ) (raw : List Bool) :=
  let m := printer a sz
  (m.machine.run i raw (m.time i)).output

def table (i : ℕ) (raw : List Bool) (k : Key (Q i)) : List Bool :=
  lookup k (keys (Q i)) (Split.split p (keys (Q i)).length (packets a sz i raw))

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
