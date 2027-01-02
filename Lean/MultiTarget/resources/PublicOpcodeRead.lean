import PublicOpcode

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
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source (Cipher)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime rows)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
open Readout.Packed.Tick.Sweep (wires)
open SynthReader (recover recover_bits bits bits_le cap charge)
open SynthReader.Selector (row positive row_length fetchPair pair_correct)
local notation "N" => (fun i => wires p (W i) (U i) (C i) (Q i) (2*Q i))
local notation "T" => (fun i => Readout.Packed.Tick.time p (W i) (U i) (C i) (4*Q i) (Q i))

def print (back : Bool) (i : ℕ) (raw : List Bool) (j : Point (Q i)) : List Bool :=
  Stack.run (stream a sz (complete a sz) back) i raw (address j) (reserve (Q i))

theorem print_eq (back : Bool) (i : ℕ) (z : Packet p (U i) (C i)) (j : Point (Q i)) :
    print a sz back i (MatrixOracle.serial true z) j =
      bits (row (W i) (2*Q i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys) back j) := by
  obtain ⟨hp,ht,hd,hR⟩ := address_spec j
  refine (Stack.run_eq (stream a sz (complete a sz) back) i z _ _ hd hR).trans ?_
  simp only [hp,ht,row]

def readRow (back : Bool) (i : ℕ) (raw : List Bool) (j : Point (Q i)) :=
  recover p (N i) (cap p (N i) (T i)) (print a sz back i raw j)

def pair (i : ℕ) (raw : List Bool) (j : Point (Q i)) :
    Option (Program p (Register p (N i)) × Program p (Register p (N i))) := do
  let f ← readRow a sz false i raw j
  let b ← readRow a sz true i raw j
  return (f.1,b.1)

theorem readRow_eq (back : Bool) (i : ℕ) (z : Packet p (U i) (C i)) (j : Point (Q i)) :
    let xs := row (W i) (2*Q i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys) back j
    readRow a sz back i (MatrixOracle.serial true z) j =
      some (block xs, charge xs (cap p (N i) (T i))) := by
  intro xs
  rw [readRow,print_eq]
  exact (recover_bits xs (positive ..) (bits_le xs (row_length ..))).1

theorem pair_eq (i : ℕ) (z : Packet p (U i) (C i)) (j : Point (Q i)) :
    pair a sz i (MatrixOracle.serial true z) j =
      fetchPair (W i) (2*Q i) z (Readout.output a i z.1.keys)
        (Readout.output_le a i z.1.keys) j.1 j.2 := by
  have same (ys : List (Source.Opcode p)) (hy : ys.length ≤ Q i) (e : ys = a.code i z.1.keys) :
      fetchPair (W i) (2*Q i) z ys hy j.1 j.2 =
        fetchPair (W i) (2*Q i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys) j.1 j.2 := by
    subst ys
    rfl
  rw [same (Readout.output a i z.1.keys) _ (a.generated i z.1.keys).2, pair_correct, pair]
  simp only [readRow_eq]
  rfl
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
