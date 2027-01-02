import BitRowsShape
import BitRowsCost
import BitCopyRows
import MatSchedule

/-! A binary digest printer with field copies from actual public input.
The machine is independent of the public keys and their equality pattern.
For each fixed number of users and work width it accepts any unary index,
challenge count and cache suffix. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 130000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p)
open Demand.Binary (keyWidth)
open Serial.Bank (Plan Fits copies fits_lit fits_copy fits_append copies_append copies_lit
  copies_copy expand_append expand_lit expand_copy take_field printer)

def cell (p : Profile) (w : ℕ) (i : Fin u) : Plan :=
  (startBits p u w).map Sum.inl ++ [.inr (i.val*keyWidth p)] ++ (innerBits p w i).map Sum.inl ++
    [.inr (i.val*keyWidth p)] ++ (endBits p u w).map Sum.inl

def plan (p : Profile) (u w : ℕ) : Plan :=
  (firstBits p).map Sum.inl ++ (List.finRange u).flatMap (cell p w) ++ (lastBits p u w).map Sum.inl

theorem fit (p : Profile) (u w : ℕ) : Fits (keyWidth p) (u*keyWidth p) (plan p u w) := by
  have fit (xs : List (Fin u)) : Fits (keyWidth p) (u*keyWidth p) (xs.flatMap (cell p w)) := by
    induction xs with
    | nil => simp [Fits]
    | cons i xs ih =>
      have e : i.val * keyWidth p + keyWidth p ≤ u * keyWidth p := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ i.isLt
      simp only [List.flatMap_cons,cell,fits_append,fits_lit,fits_copy,e,ih,and_self]
  simp only [plan,fits_append,fits_lit,fit,and_self]

theorem copy_count (p : Profile) (u w : ℕ) : copies (plan p u w) = 2*u := by
  have count (xs : List (Fin u)) : copies (xs.flatMap (cell p w)) = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,copies_append,ih]
      simp only [cell,copies_append,copies_lit,copies_copy,List.length_cons]
      omega
  simp only [plan,copies_append,copies_lit,count,List.length_finRange,Nat.zero_add,Nat.add_zero]

variable (w : ℕ)

theorem at_user (i : Fin u) :
    ((sourceInput keys).drop (i.val*keyWidth p)).take (keyWidth p) = Demand.Binary.key (keys i) :=
  take_field (keyWidth p) (fun j => Demand.Binary.key (keys j))
    (fun j => Demand.Binary.key_length (keys j)) i

theorem expanded : Serial.Bank.expand (keyWidth p) (sourceInput keys) (plan p u w) =
    Demand.Binary.encode (tape keys w) := by
  have fields (xs : List (Fin u)) :
      Serial.Bank.expand (keyWidth p) (sourceInput keys) (xs.flatMap (cell p w)) =
        xs.flatMap (sectionBits keys w) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,expand_append,ih]
      simp only [cell,expand_append,expand_lit,expand_copy,at_user,sectionBits]
  rw [binary,plan,expand_append,expand_append,expand_lit,expand_lit,fields]

def machine (p : Profile) (u w : ℕ) := printer (keyWidth p) (plan p u w)

theorem emitted (n : ℕ) (tail : List Bool) :
    (machine p u w).emits n (sourceInput keys ++ tail) (n + (machine p u w).states)
      (Demand.Binary.encode (tape keys w)) := by
  rw [← expanded]
  exact Serial.Bank.emits_tail (keyWidth p) n (plan p u w) (sourceInput keys) tail (by rw [sourceInput_exact]; exact fit p u w)

theorem serial_emit {c : ℕ} (cache : Bool) (n : ℕ) (z : Packet p u c) :
    (machine p u w).emits n (serial cache z) (n + (machine p u w).states)
      (Demand.Binary.encode (tape z.1.keys w)) := by
  cases cache
  · rw [serial,ite_eq_right (by decide),publicInput]
    exact emitted z.1.keys w n _
  · rw [serial,ite_eq_left rfl,publicInput,List.append_assoc]
    exact emitted z.1.keys w n _

def uniform (p : Profile) (u w : ℕ) (cache : Bool) (caps : ℕ → ℕ) :
    Uniform (X:=fun n => Packet p u (caps n)) (fun _ => serial cache)
      (fun _ z => Demand.Binary.encode (tape z.1.keys w)) where
  machine := machine p u w
  time n := n + (machine p u w).states
  polynomial := Poly.size.add (Poly.const _)
  generates n z := serial_emit w cache n z

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
