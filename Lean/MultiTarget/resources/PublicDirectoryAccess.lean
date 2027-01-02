import PublicDirectoryRead
import PublicDirectoryWalk
import PublicSeriesBits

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
set_option maxHeartbeats 230000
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

/-! Look up every scheduled address exactly once. Each lookup starts at
the beginning of the two lists. Charge the complete key list and the
inspections and copies counted by the bit-level traversal. Allow the
input and output lists to coexist, including bit-stuffing, row markers
and the comparison register. -/
def keyRows (q : ℕ) := (keys q).map Access.code

def accessTime (i : ℕ) :=
  let n := (keys (Q i)).length
  n * Access.width (Q i) + n * Access.one (Q i) n (bitBound a sz i)

def accessSpace (i : ℕ) :=
  let n := (keys (Q i)).length
  2*(n*Access.width (Q i) + bitBound a sz i + bitBound a sz i) + 3*n + Access.width (Q i)

variable (i : ℕ) (z : Packet p (U i) (C i))
local notation "ks" => keys (Q i)
local notation "encoded" => keyRows (Q i)
local notation "rows" => Split.split p (List.length (keys (Q i))) (packets a sz i (MatrixOracle.serial true z))

def visitKey (k : Key (Q i)) := Access.walk (Access.code k) encoded rows

theorem visitKey_eq (k : Key (Q i)) :
    (visitKey a sz i z k).1 = bytes a sz i z k := by
  rw [visitKey,keyRows,lookup_bits,split_eq]
  exact lookup_map _ _ _ (mem_keys k)

def accessSpent :=
  (encoded).flatten.length + ((ks).map fun k => (visitKey a sz i z k).2).sum

def accessLive :=
  let out := (ks).map fun k => (visitKey a sz i z k).1
  2*((encoded).flatten.length + (rows).flatten.length + out.flatten.length) +
    ((encoded).length + (rows).length + out.length) + Access.width (Q i)

private theorem mapped_sum {J : Type} {b : ℕ} (l : List J) (f : J → ℕ) (h : ∀ j, f j ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*b)]
    exact Nat.add_le_add (h j) ih

theorem key_bits_le (q : ℕ) : (keyRows q).flatten.length ≤ (keys q).length * Access.width q := by
  rw [keyRows,List.length_flatten,List.map_map]
  exact mapped_sum _ _ Access.code_length

theorem access_charged :
    accessSpent a sz i z ≤ accessTime a sz i ∧ accessLive a sz i z ≤ accessSpace a sz i := by
  have h := key_bits_le (Q i)
  have hr : (rows).flatten.length ≤ bitBound a sz i := by
    rw [split_eq]
    exact (congrArg List.length (words_eq a sz i z).symm).le.trans (words_le a sz i z)
  constructor
  · refine Nat.add_le_add h (mapped_sum _ _ ?_)
    intro k
    exact (Access.walk_le k ks rows).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hr) _)
  · unfold accessLive accessSpace
    simp only [visitKey_eq,split_eq,keyRows,List.length_map] at h hr ⊢
    have hr' : ((ks).map (fun k => bytes a sz i z k)).flatten.length ≤ bitBound a sz i := hr
    omega

include sz in
theorem key_count_poly : Poly (fun i => (keys (Q i)).length) := by
  have h := fixed_input X
  simp only [keys_length]
  exact ((Poly.const 1).add ((Poly.const 2).mul (Expr.passes.good h).value)).add
    ((Poly.const 3).mul (Expr.rows.good h).value)

theorem access_poly : Poly (accessTime a sz) ∧ Poly (accessSpace a sz) := by
  have n : Poly (fun i => (keys (Q i)).length) := key_count_poly a sz
  have w : Poly (fun i => Access.width (Q i)) :=
    ((Poly.const 6).mul (fixed_input X).depth.value).add (Poly.const 8)
  have b := bits_poly a sz
  have oneP := Poly.const 1
  have cost := (oneP.add (((Poly.const 16).mul (w.add oneP)).mul n)).add ((Poly.const 4).mul b)
  exact ⟨(n.mul w).add (n.mul cost),
    (((Poly.const 2).mul (((n.mul w).add b).add b)).add ((Poly.const 3).mul n)).add w⟩

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
