import BitPrint
import BitContract

/-! Exact size of the binary single-digest printer, including both copies
of the public key. This particular encoding reserves the two header fields
even on simple cursor instructions. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify Assembler
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem total (n : ℕ) :
    2*((List.finRange n).map (fun i => i.val+3)).sum = n*n+5*n := by
  have incr {m : ℕ} (ys : List (Fin m)) :
      (ys.map (fun i => i.val+1+3)).sum = (ys.map (fun i => i.val+3)).sum + ys.length := by
    induction ys with
    | nil => rfl
    | cons i ys ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Fin.val_succ,Fin.val_zero,incr,List.length_finRange]
    rw [Nat.succ_mul n (n+1),Nat.mul_succ n n,Nat.mul_succ 5 n]
    omega

private theorem tap_count (p : Profile) (w : ℕ) :
    2*(ins (grabs p w)).length = field p*field p+5*field p := by
  have taps (ys : List (Fin (field p))) :
      (ins (w:=field p+w) (p:=p) (ys.flatMap fun i =>
          capture (Fin.castAdd (w+1) i) (.inr i))).length =
        (ys.map (fun i => i.val+3)).sum := by
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      rw [List.flatMap_cons,ins,List.flatMap_append,List.length_append,← ins,← ins,ih]
      simp [ins,capture,instruction,issue,move]
  rw [grabs,taps,List.map_reverse,List.sum_reverse,total]

def count (f : ℕ) := (f*f+17*f+52)/2
variable {p : Profile} (v : Pub p) (w : ℕ)

theorem tokens_exact : (tokens (digest v) w).length = count (field p) := by
  have h := tap_count p w
  rw [skeleton]
  simp only [front,middle,last,List.length_append,List.length_cons,List.length_nil,
    flip,seek,ctrl,instruction,issue,move,List.length_replicate,Fin.val_zero,Fin.val_natAdd,count]
  omega

private theorem copy_steps (k : ℕ) : (Serial.copy (k+1)).length + 1 = 2*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Serial.copy,List.length_cons,List.length_append,List.length_singleton]
    omega

private theorem plan_steps (a b c : List Bool) (x : List Bool) (hx : 0 < x.length) :
    (Serial.program x.length (layout a b c)).length + 2 =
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
  have h := copy_steps (x.length-1)
  rw [Nat.sub_add_cancel hx] at h
  omega

theorem states (p : Profile) (w : ℕ) : (reader p w).states =
    count (field p)*(23+2*portWidth p)+2*keyWidth p := by
  have ne : Nonempty (Pub p) := Fintype.card_pos_iff.mp (by rw [Storage.pub_card]; exact pow_pos (by decide) _)
  let x : Pub p := Classical.choice ne
  have e : (Serial.program (key x).length (plan p w)).length + 2 =
      (Serial.expand (key x) (plan p w)).length + 2*(key x).length :=
    plan_steps _ _ _ _ (by rw [key_length]; exact key_positive p)
  rw [key_length,exact_bits,encoded_size,tokens_exact] at e
  exact e

theorem concrete (gen : Frodo.KEM.Generator) (w n : ℕ) :
    let p : Profile := ⟨.l640,.standard,gen⟩
    (reader p w).states = 7586972722 ∧ (uniform p w).time n = n + 7586972722 := by
  intro p
  have pe : portWidth p = 407619 := by
    unfold portWidth keyBits
    rw [BitContract.row_length]
    unfold Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra Profile.pkBytes Profile.packedBytes
    rw [show p.n = 640 by rfl, show p.secBytes = 16 by rfl, show p.d = 15 by rfl,
      show p.saltBytes = 32 by rfl, show p.seedSEBytes = 32 by rfl]
    decide
  have st : (reader p w).states = 7586972722 := by
    rw [states,pe]
    unfold keyWidth Profile.pkBytes Profile.packedBytes field
    rw [show p.n = 640 by rfl, show p.secBytes = 16 by rfl, show p.d = 15 by rfl]
    decide
  exact ⟨st,congrArg (n+·) st⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
