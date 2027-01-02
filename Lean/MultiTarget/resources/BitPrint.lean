import BitTemplate
import BitSerial

/-! A real binary description generator for one variable public key.
Only the two occurrences of the public operand depend on the input.
This changes the output format. The old atomic-token Uniform witness
cannot implement this printer with the same control bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def layout (a b c : List Bool) : List (Option Bool) :=
  a.map some ++ [none] ++ b.map some ++ [none] ++ c.map some

theorem substitute (a b c x : List Bool) :
    Serial.expand x (layout a b c) = a ++ x ++ b ++ x ++ c := by
  have lit (ys : List Bool) : Serial.expand x (ys.map some) = ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,Serial.expand,List.flatMap_cons,← Serial.expand,ih]
      rfl
  have cat (ys zs : List (Option Bool)) :
      Serial.expand x (ys++zs) = Serial.expand x ys ++ Serial.expand x zs := List.flatMap_append
  simp only [layout,cat,lit,show Serial.expand x [none] = x by simp [Serial.expand]]

theorem micro_length (a b c x : List Bool) :
    (Serial.program x.length (layout a b c)).length ≤
      (Serial.expand x (layout a b c)).length + 2*x.length := by
  have lit (ys : List Bool) : (Serial.program x.length (ys.map some)).length = ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,Serial.program,List.flatMap_cons,← Serial.program,
        List.length_append,ih,List.length_cons]
      exact Nat.add_comm 1 _
  have cat (ys zs : List (Option Bool)) :
      Serial.program x.length (ys++zs) =
        Serial.program x.length ys ++ Serial.program x.length zs := List.flatMap_append
  rw [substitute]
  simp only [layout,cat,List.length_append,lit,
    show Serial.program x.length [none] = Serial.copy x.length by simp [Serial.program]]
  have := Serial.length_copy x.length
  omega

variable {p : Profile} (v : Pub p) (w : ℕ)

def plan (p : Profile) (w : ℕ) :=
  layout (encode (front p w) ++ left p) (right p ++ encode (middle p w) ++ left p)
    (right p ++ encode (last p w))

theorem exact_bits : Serial.expand (key v) (plan p w) = encode (tokens (digest v) w) := by
  rw [plan,substitute,sections]

def reader (p : Profile) (w : ℕ) :=
  Serial.machine (Serial.program (keyWidth p) (plan p w))

def limit (p : Profile) (w : ℕ) := bound p w + 2*keyWidth p + 2

theorem control (p : Profile) (w : ℕ) : (reader p w).states ≤ limit p w := by
  have nx : Nonempty (Pub p) := Fintype.card_pos_iff.mp (by rw [Storage.pub_card]; exact pow_pos (by decide) _)
  let x : Pub p := Classical.choice nx
  have short :
      (Serial.program (key x).length (plan p w)).length ≤
        (Serial.expand (key x) (plan p w)).length + 2*(key x).length := micro_length _ _ _ _
  rw [key_length,exact_bits] at short
  change (Serial.program (keyWidth p) (plan p w)).length + 2 ≤ _
  exact Nat.add_le_add_right (short.trans (Nat.add_le_add_right (description_bits x w) _)) _

theorem generates (n : ℕ) :
    (reader p w).emits n (key v) (n + (reader p w).states) (encode (tokens (digest v) w)) := by
  have ok := Serial.emits (keyWidth p) n (plan p w) (key v) (key_length v)
  rw [exact_bits] at ok
  change (reader p w).emits _ _ (n + ((Serial.program (keyWidth p) (plan p w)).length + 2)) _
  rwa [show n + ((Serial.program (keyWidth p) (plan p w)).length + 2) =
      n+1+((Serial.program (keyWidth p) (plan p w)).length+1) by omega]

def uniform (p : Profile) (w : ℕ) :
    Uniform (X:=fun _ => Pub p) (fun _ => key)
      (fun _ v => encode (tokens (digest v) w)) where
  machine := reader p w
  time n := n + (reader p w).states
  polynomial := Poly.size.add (Poly.const _)
  generates n x := generates x w n

theorem costs (p : Profile) (w n : ℕ) :
    (uniform p w).time n ≤ n + limit p w ∧
    (uniform p w).space n (keyWidth p) ≤ 11*n+9*limit p w+3*keyWidth p+10 := by
  have c := control p w
  refine ⟨Nat.add_le_add_left c _,?_⟩
  unfold Uniform.space Machine.space
  simp only [uniform,symbolWidth,Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

/-- Any tape whose serialization was printed has the full projected
semantics and measured cost, including erasure of the private response. -/
theorem checked (n d : ℕ) (h : PrivateCoins.Tape p) (T : Table p)
    (ts : List (Token p)) (k : ℕ) (run : (reader p w).emits n (key v) k (encode ts)) :
    let s := parse (field p+w) ts
    prepared (gate h T s.boot) s.initial =
      Loader.vector (view p (field p) w (privateCode p (h (.inl v)),initial p (w+1))) ∧
    blockPhysical d (program (digest v) w) ≤ field p + (2*localRate (portWidth p)+4) +
      2*queryWork d (Figure5LimitedEncoding.bits p)+1 := by
  have e := injective ((reader p w).unique run (generates v w n))
  subst ts
  refine ⟨parsed (digest v) w h T,?_⟩
  rw [primitive_bill,one_row]
  simp only [addr,requestPrice,List.length_cons,List.length_nil,Nat.zero_add,one_mul,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (UniformGate.hash_cost p d)) _) _

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
