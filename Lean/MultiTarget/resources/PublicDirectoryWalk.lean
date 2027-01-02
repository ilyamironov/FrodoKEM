import PublicDirectoryKeys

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

/-! Compare self-delimiting binary keys and traverse the row lists in
lockstep. The counter charges the bit comparisons, passing over each
visited key and row, returning the cursors, and copying a matching row. -/
namespace Access

def compareBits : List Bool → List Bool → Bool × ℕ
  | [], [] => (true,1)
  | b::bs, c::cs =>
    let out := compareBits bs cs
    (b == c && out.1,4+out.2)
  | _, _ => (false,1)

theorem compare_eq (bs cs : List Bool) : (compareBits bs cs).1 = true ↔ bs = cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [compareBits]
  | cons b bs ih => cases cs <;> simp [compareBits,ih]

theorem compare_le (bs cs : List Bool) : (compareBits bs cs).2 ≤ 4*bs.length+1 := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [compareBits]
  | cons b bs ih =>
    cases cs with
    | nil => simp [compareBits]
    | cons c cs =>
      have := ih cs
      simp only [compareBits,List.length_cons]
      omega

def walk (key : List Bool) : List (List Bool) → List (List Bool) → List Bool × ℕ
  | c::cs, b::bs =>
    let cmp := compareBits key c
    let price := cmp.2 + 4*(key.length + c.length + b.length + 2)
    if cmp.1 then (b,price)
    else
      let next := walk key cs bs
      (next.1,price + next.2)
  | _, _ => ([],1)

def one (q n bits : ℕ) := 1 + 16*(width q+1)*n + 4*bits

theorem walk_le (k : Key q) (l : List (Key q)) (bs : List (List Bool)) :
    (walk (code k) (l.map code) bs).2 ≤ one q l.length bs.flatten.length := by
  unfold one
  induction l generalizing bs with
  | nil => cases bs <;> simp [walk]
  | cons j l ih =>
    cases bs with
    | nil => simp [walk]
    | cons b bs =>
      have hk := code_length k
      have hj := code_length j
      have hc := compare_le (code k) (code j)
      have tail := ih bs
      simp only [Nat.mul_succ] at tail
      simp only [List.map_cons,walk,List.length_cons,List.flatten_cons,List.length_append,Nat.mul_succ]
      split <;> simp only <;> omega

end Access

theorem lookup_bits (k : Key q) (l : List (Key q)) (bs : List (List Bool)) :
    (Access.walk (Access.code k) (l.map Access.code) bs).1 = lookup k l bs := by
  induction l generalizing bs with
  | nil => cases bs <;> rfl
  | cons j l ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons,Access.walk,Access.compare_eq,Access.code_inj.eq_iff,lookup]
      split <;> first | rfl | exact ih bs
end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
