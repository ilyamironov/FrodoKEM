import PublicSequence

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
open SynthReader.Selector (Phase)
variable {q : ℕ}
inductive Key (q : ℕ) where
  | start
  | tick (phase : Phase q) (j : Fin (4*q)) (back : Bool)
  | prepare (j : Fin (q+q+1))
  | address (j : Fin (q+q+1))
  | decision (j : Fin (q+q+1))
  deriving DecidableEq

def phaseKeys (b : Phase q) :=
  (List.ofFn fun j : Fin (4*q) => [Key.tick b j false, Key.tick b j true]).flatten

def testKeys (q : ℕ) (j : Fin (q+q+1)) :=
  [Key.prepare (q:=q) j,Key.address j,Key.decision j]

def probeKeys (q : ℕ) (j : Fin (q+q)) :=
  phaseKeys (q:=q) (.inr (.inl j)) ++ testKeys q j.castSucc ++ phaseKeys (q:=q) (.inr (.inr j))

def keys (q : ℕ) :=
  [Key.start (q:=q)] ++ phaseKeys (q:=q) (.inl 0) ++
    (List.ofFn (probeKeys q)).flatten ++ testKeys q (Fin.last (q+q))

theorem mem_phase (b : Phase q) (j : Fin (4*q)) (back : Bool) :
    Key.tick b j back ∈ phaseKeys b := by
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
  cases back <;> simp

theorem mem_probe (j : Fin (q+q)) {k : Key q} (h : k ∈ probeKeys q j) : k ∈ keys q :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩))

theorem mem_test (j : Fin (q+q+1)) {k : Key q} (h : k ∈ testKeys q j) : k ∈ keys q := by
  induction j using Fin.lastCases with
  | last => exact List.mem_append_right _ h
  | cast j => exact mem_probe j (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_keys (k : Key q) : k ∈ keys q := by
  cases k with
  | start => simp [keys]
  | tick b j back =>
    rcases b with h | i | i
    · rw [Subsingleton.elim h 0]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_phase ..)))
    · exact mem_probe i (List.mem_append_left _ (List.mem_append_left _ (mem_phase ..)))
    · exact mem_probe i (List.mem_append_right _ (mem_phase ..))
  | prepare j | address j | decision j => exact mem_test j (by simp [testKeys])

def lookup (k : Key q) : List (Key q) → List (List Bool) → List Bool
  | j::js,b::bs => if k = j then b else lookup k js bs
  | _,_ => []

theorem lookup_map (f : Key q → List Bool) (k : Key q) (l : List (Key q)) (h : k ∈ l) :
    lookup k l (l.map f) = f k := by
  induction l with
  | nil => simp at h
  | cons j t ih =>
    rw [List.map_cons,lookup]
    split
    · subst j; rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

private theorem len {n : ℕ} (f : Fin n → List (Key q)) {m : ℕ} (h : ∀ i, (f i).length = m) :
    (List.ofFn f).flatten.length = n*m := by
  rw [List.length_flatten,List.map_ofFn]
  simp only [Function.comp_def,h,List.ofFn_const,List.sum_replicate,smul_eq_mul]

theorem phase_length (b : Phase q) : (phaseKeys b).length = 4*q*2 :=
  len _ (by intros;rfl)

theorem keys_length (q : ℕ) :
    (keys q).length = 1 + 2*SynthReader.Selector.count q + 3*(q+q+1) := by
  have h : (List.ofFn (probeKeys q)).flatten.length = (q+q)*(4*q*2+3+4*q*2) :=
    len _ (by intros; rw [probeKeys,List.length_append,List.length_append,phase_length,phase_length];rfl)
  rw [keys,List.length_append,List.length_append,List.length_append,h,phase_length]
  simp only [testKeys,List.length_cons,List.length_nil,SynthReader.Selector.count]
  ring
end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
