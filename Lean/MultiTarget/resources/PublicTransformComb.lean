import PublicTransformCode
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
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Transform
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing fields reverseTag fields_dagger RawGate challenge Challenge)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Bennett (Bin gateCodes)
open Source.Adaptive.Readout.PackedDetector (A F)
open Assembler (literal)
variable {p : Profile} {w u c n : ℕ} {I J : Type}

/-! The packed disjunction is a right comb. First print each leaf in
slot order. Starting at the last slot, join the value of each leaf to
the accumulated disjunction of the remaining slots. -/
open Readout.PackedDetector (anyOf anyOf_nodes)

def prefixRows (p : Profile) (src : I → ℕ) (f : J → Tree I) (n k : ℕ) (l : List J) :=
  (List.ofFn (fun j : Fin l.length => code p src (f l[j]) (k+j.val*n))).flatten

def mergeRow (p : Profile) (m n k j : ℕ) :=
  let a := k+j*n+(n-1)
  let b := k+m*(n+1)-(j+1)
  join p a b (b+1) .or

def suffixRows (p : Profile) (m n k : ℕ) :=
  (List.ofFn (fun j : Fin m => mergeRow p m n k j.val)).reverse.flatten

theorem prefix_cons (p : Profile) (src : I → ℕ) (f : J → Tree I) (n k : ℕ)
    (j : J) (l : List J) :
    prefixRows p src f n k (j::l) =
      code p src (f j) k ++ prefixRows p src f n (k+n) l := by
  simp only [prefixRows,List.length_cons,List.ofFn_succ,List.flatten_cons,Fin.val_zero,
    Nat.zero_mul,Nat.add_zero,Fin.val_succ]
  congr 2
  apply congrArg List.ofFn
  funext i
  rw [Nat.succ_mul]
  congr 1
  omega

theorem suffix_succ (p : Profile) (m n k : ℕ) :
    suffixRows p (m+1) n k = suffixRows p m n (k+n) ++ mergeRow p (m+1) n k 0 := by
  have eq : (fun j : Fin m => mergeRow p (m+1) n k j.succ.val) =
      (fun j : Fin m => mergeRow p m n (k+n) j.val) := by
    funext j
    simp only [mergeRow,Fin.val_succ,Nat.succ_mul]
    congr 1 <;> omega
  rw [suffixRows,List.ofFn_succ,eq,List.reverse_cons,List.flatten_append]
  simp only [Fin.val_zero,List.flatten_cons,List.flatten_nil,List.append_nil,suffixRows]

theorem walk (p : Profile) (src : I → ℕ) (f : J → Tree I) (n : ℕ)
    (hf : ∀ j, (f j).nodes = n) (l : List J) (k : ℕ) :
    code p src (anyOf f l) k =
      prefixRows p src f n k l ++ suffixRows p l.length n k := by
  induction l generalizing k with
  | nil => simp [anyOf,code,prefixRows,suffixRows]
  | cons j l ih =>
    have a := (f j).last_succ k
    rw [hf] at a
    rw [anyOf,code,prefix_cons,List.length_cons,suffix_succ,a,ih]
    simp only [mergeRow,Readout.Bennett.Formula.last,hf,anyOf_nodes f l n hf,
      Nat.succ_mul,List.append_assoc,Nat.zero_mul,Nat.add_zero]
    congr 4 <;> omega

end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
