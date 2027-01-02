import BitRows
import BitEncoding

/-! A digest loader whose request order is the order of users in the
public input. It writes separate slices even if some public keys coincide.
The generated instruction skeleton never branches on key equality. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p)

open Fetch
variable (w : ℕ)

theorem size : (code keys w).length = u * (width p + 8) := by
  have len (i : Fin u) : (chunk keys w i).length = width p + 8 := by
    simp [chunk,batchAt,ask,samples,sampleBit,capture,List.length_flatMap,slice,Function.comp_def,List.map_const']
  rw [code,List.length_flatMap]
  simp_rw [len]
  simp [List.map_const']

theorem encoded_bound :
    (Demand.Binary.encode (tape keys w)).length ≤
      (3*(u*width p+w)+6) * (u*(width p+8)+1) * (23+2*portWidth p) := by
  rw [Demand.Binary.encoded_size]
  apply Nat.mul_le_mul_right
  have le := StructPort.stream_length (w:=slots p u+w) (code keys w)
  rw [size] at le
  exact le

theorem charge (price : Op p (slots p u+(w+1)) → ℕ) (tapCost swapCost xCost : ℕ)
    (tap : ∀ j i, price (.tap j i) = tapCost)
    (swap : ∀ r s i, price (.localGate (.swap r s i)) = swapCost)
    (flip : ∀ i, price (.localGate (.x i)) = xCost) :
    ((code keys w).map price).sum =
      u * (width p*tapCost + (2*swapCost + 4*xCost) + 2*price .privateHash) := by
  have grabs (l : List (Fin (slots p u))) :
      ((samples (pick keys) w l).map price).sum = l.length*tapCost := by
    induction l with
    | nil => simp [samples]
    | cons j l ih =>
      rw [samples,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.map_append,
        List.sum_append,← samples,ih,List.length_cons,Nat.succ_mul]
      simp [sampleBit,capture,tap]
  have each (i : Fin u) : ((chunk keys w i).map price).sum =
      width p*tapCost + (2*swapCost+4*xCost) + 2*price .privateHash := by
    simp only [chunk,batchAt,ask,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,grabs,swap,flip,row,query,slice,List.length_map,List.length_finRange]
    omega
  have all (xs : List (Fin u)) : ((xs.flatMap (chunk keys w)).map price).sum =
      xs.length * (width p*tapCost + (2*swapCost + 4*xCost) + 2*price .privateHash) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,each,List.length_cons,Nat.succ_mul xs.length,
        Nat.add_comm]
  simpa only [code,List.length_finRange] using all (List.finRange u)

theorem calls : (block (code keys w)).calls = 2*u := by
  let price (op : Op p (slots p u+(w+1))) := op.lower.weighted 1 0 0
  have eq (xs : List (Op p (slots p u+(w+1)))) :
      (block xs).weighted 1 0 0 = (xs.map price).sum := by
    induction xs with
    | nil => rfl
    | cons o xs ih => exact congrArg (price o + ·) ih
  rw [Program.weighted_calls,eq,charge keys w price 0 0 0
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl),show price .privateHash = 1 by rfl]
  simp [Nat.mul_comm]

theorem price (d : ℕ) :
    blockPhysical d (code keys w) ≤
      u * (width p + (2*localRate (portWidth p) + 4) +
        2*queryWork d (Figure5LimitedEncoding.bits p)) + 1 := by
  change ((code keys w).map (Op.physical d)).sum + 1 ≤ _
  rw [charge keys w _ 1 (localRate (portWidth p)) 1
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl),Nat.mul_one,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (UniformGate.hash_cost p d)) _)) _

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
