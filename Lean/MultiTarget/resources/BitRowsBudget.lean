import BitRowsPrint

/-! Explicit bit lengths for every multi-user digest computation. Count the actual
offsets of both public-key copies, including returning the input head. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p) (w : ℕ)
open Demand.Binary (keyWidth)
open Serial.Bank (Plan)

private theorem offsets (n k : ℕ) :
    2*((List.finRange n).map (fun j => j.val*k)).sum + n*k = n*n*k := by
  have add {m : ℕ} (ys : List (Fin m)) :
      (ys.map (fun j => (j.val+1)*k)).sum = (ys.map (fun j => j.val*k)).sum + ys.length*k := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      rw [Nat.succ_mul i.val,Nat.succ_mul ys.length]
      omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Fin.val_succ,Fin.val_zero,add,List.length_finRange]
    rw [Nat.succ_mul n k,Nat.succ_mul n (n+1),Nat.mul_succ n n,Nat.add_mul,Nat.add_mul,
      Nat.succ_mul n k]
    omega

private def fee (k : ℕ) (xs : Plan) := (xs.map (Serial.Bank.charge k)).sum

private theorem fee_cat (k : ℕ) (xs ys : Plan) :
    fee k (xs ++ ys) = fee k xs + fee k ys := by simp [fee]

private theorem fee_lit (k : ℕ) (xs : List Bool) : fee k (xs.map Sum.inl) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + fee k (xs.map Sum.inl) = xs.length + 1
    rw [ih,Nat.add_comm]

private theorem fee_copy (k d : ℕ) (pos : 0 < k) :
    fee k [.inr d] + 1 = 2*(d+k) := by
  simp only [fee,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Serial.Bank.charge,ite_eq_right (Nat.ne_of_gt pos)]
  omega

theorem states_exact : (machine p u w).states + 2*u =
    (Demand.Binary.encode (tape keys w)).length + 2*(u*u*keyWidth p) + 2 := by
  have each (i : Fin u) : fee (keyWidth p) (cell p w i) + 2 =
      (sectionBits keys w i).length + 4*(i.val*keyWidth p) + 2*keyWidth p := by
    simp only [cell,fee_cat,fee_lit,sectionBits,List.length_append,Demand.Binary.key_length]
    have h := fee_copy (keyWidth p) (i.val*keyWidth p) (Demand.Binary.key_positive p)
    omega
  have all (xs : List (Fin u)) : fee (keyWidth p) (xs.flatMap (cell p w)) + 2*xs.length =
      (xs.flatMap (sectionBits keys w)).length +
        4*(xs.map (fun i => i.val*keyWidth p)).sum + 2*(xs.length*keyWidth p) := by
    induction xs with
    | nil => simp [fee]
    | cons i xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,fee_cat,List.length_cons,List.length_append,
        List.map_cons,List.sum_cons,Nat.succ_mul xs.length]
      have h := each i
      omega
  rw [machine,Serial.Bank.states_eq,binary,← fee]
  simp only [plan,fee_cat,fee_lit,List.length_append]
  have a := all (List.finRange u)
  rw [List.length_finRange] at a
  have b := offsets u (keyWidth p)
  omega

def maxStates (p : Profile) (u w : ℕ) :=
  (3*(u*width p+w)+6) * (u*(width p+8)+1) * (23+2*portWidth p) +
    2*(u*u*keyWidth p) + 2

theorem control (p : Profile) (u w : ℕ) : (machine p u w).states ≤ maxStates p u w := by
  have ne : Nonempty (Pub p) := Fintype.card_pos_iff.mp (by rw [Storage.pub_card]; exact pow_pos (by decide) _)
  let k : Fin u → Pub p := fun _ => Classical.choice ne
  have h := states_exact k w
  have b := encoded_bound k w
  unfold maxStates
  omega

theorem costs (p : Profile) (u w : ℕ) (cache : Bool) (caps : ℕ → ℕ) (n a : ℕ) :
    (uniform p u w cache caps).time n ≤ n + maxStates p u w ∧
    (uniform p u w cache caps).space n a ≤ 11*n+9*maxStates p u w + 3*a + 10 := by
  have e := control p u w
  refine ⟨Nat.add_le_add_left e _,?_⟩
  change (Serial.Bank.printer (keyWidth p) (plan p u w)).space n a
    (n+(Serial.Bank.printer (keyWidth p) (plan p u w)).states) ≤ _
  rw [Serial.Bank.space]
  unfold machine at e
  omega

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
