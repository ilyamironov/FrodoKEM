import PublicDirectoryWords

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

def flatten {q : ℕ} (f : Key q → List Bool) (l : List (Key q)) := (l.map f).flatten
theorem flatten_append {q : ℕ} (f : Key q → List Bool) (l r : List (Key q)) :
    flatten f (l ++ r) = flatten f l ++ flatten f r := by
  simp only [flatten,List.map_append,List.flatten_append]

private theorem many {q n : ℕ} (f : Key q → List Bool) (l : Fin n → List (Key q)) :
    flatten f (List.ofFn l).flatten = (List.ofFn fun j => flatten f (l j)).flatten := by
  induction n with
  | zero => simp [flatten]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,flatten_append,ih,List.ofFn_succ,List.flatten_cons]

theorem sweep_eq (mode probe : ℕ) (b : Phase (Q i))
    (e : ∀ j, Selector.phaseAt [j,probe,mode] = SynthReader.Selector.pass b) :
    flatten data (phaseKeys b) = sweep a i z mode probe := by
  rw [phaseKeys,many,sweep]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  rw [pair_eq a sz i z mode probe j.val b (e _) j.isLt]
  simp [flatten,bytes]

theorem detector_eq (j : Fin (Q i+Q i+1)) :
    flatten data (testKeys (Q i) j) = test a sz i z (SynthReader.Detector.index j) := by
  simp only [flatten,testKeys,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil,bytes]
  rw [Prepare.print_eq a sz (Prepare.script a sz) i z j]
  rfl

theorem probe_eq (j : Fin (Q i+Q i)) :
    flatten data (probeKeys (Q i) j) = visit a sz i z j.val := by
  rw [probeKeys,flatten_append,flatten_append,
    sweep_eq a sz i z 1 j.val _ (fun _ => rfl),
    sweep_eq a sz i z 2 j.val _ (fun _ => rfl),detector_eq,visit]
  simp only [SynthReader.Detector.index,Fin.val_castSucc,ite_eq_left j.isLt]

theorem words_eq : words a sz i z = flatten data (keys (Q i)) := by
  rw [words,keys,flatten_append,flatten_append,flatten_append,
    sweep_eq a sz i z 0 0 _ (fun _ => rfl),many,detector_eq]
  simp only [probe_eq,SynthReader.Detector.index,Fin.val_last,ite_eq_right (Nat.lt_irrefl _)]
  simp only [flatten,bytes,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil]

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
