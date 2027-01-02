import BitShortRowsRead
import BitShortMachine
import BitPrefixSucc
import MatSchedule

/-! One binary printer per profile and count convention. The unary index
is the number of users, or one less for a positive-size family. Cache
and challenge fields may follow the key bank. When the input is the
key bank alone, a smaller control handles any polynomial count family. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def users (plus : Bool) (n : ℕ) := n + plus.toNat

def machine (p : Profile) (plus : Bool) : Machine Bool :=
  if plus then PrefixCopy.Succ.machine (keyWidth p) (payload p)
  else PrefixCopy.machine (keyWidth p) (payload p)

def steps (p : Profile) (plus : Bool) (n : ℕ) :=
  (keyWidth p+2)*users plus n + 2*field p + 19

theorem time_poly (p : Profile) (plus : Bool) : Poly (steps p plus) :=
  (((Poly.const _).mul (Poly.size.add (Poly.const _))).add (Poly.const _)).add (Poly.const _)

theorem state_count (p : Profile) (plus : Bool) :
    (machine p plus).states = keyWidth p + 2*field p + 19 + plus.toNat := by
  cases plus <;> simp only [machine,Bool.toNat_false,Bool.toNat_true,
    Bool.false_eq_true,↓reduceIte,PrefixCopy.states,PrefixCopy.Succ.states,
    payload_length] <;> omega

theorem costs (p : Profile) (plus : Bool) (n a : ℕ) :
    (machine p plus).space n a (steps p plus n) =
      3*n + 3*a + keyWidth p + 2*field p + 29 + plus.toNat + 8*steps p plus n := by
  unfold Machine.space symbolWidth
  rw [state_count,Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

variable {p : Profile} (plus : Bool) (n : ℕ)

theorem emitted (keys : Fin (users plus n) → Pub p) (rest : List Bool) :
    (machine p plus).emits n (sourceInput keys ++ rest) (steps p plus n) (stream keys) := by
  have e : steps p plus n =
      PrefixCopy.time (keyWidth p) (payload p) (users plus n) := by
    rw [steps,PrefixCopy.time,payload_length]
    omega
  rw [e]
  cases plus
  · exact PrefixCopy.emits _ _ _ _ _ (key_bits keys)
  · exact PrefixCopy.Succ.emits _ _ _ _ _ (key_bits keys)

theorem serial_emit {c : ℕ} (cache : Bool) (z : Packet p (users plus n) c) :
    (machine p plus).emits n (serial cache z) (steps p plus n) (stream z.1.keys) := by
  cases cache
  · rw [serial,ite_eq_right (by decide),publicInput]
    exact emitted plus n z.1.keys _
  · rw [serial,ite_eq_left rfl,publicInput,List.append_assoc]
    exact emitted plus n z.1.keys _

def uniform (p : Profile) (plus cache : Bool) (caps : ℕ → ℕ) :
    Uniform (X:=fun n => Packet p (users plus n) (caps n)) (fun _ => serial cache)
      (fun _ z => stream z.1.keys) where
  machine := machine p plus
  time := steps p plus
  polynomial := time_poly p plus
  generates n z := serial_emit plus n cache z

theorem live {c : ℕ} (cache : Bool) (z : Packet p (users plus n) c)
    (t : ℕ) (ht : t ≤ steps p plus n) :
    ((machine p plus).run n (serial cache z) t).space ≤
      3*n + 3*(inputSize p (users plus n) c +
        (if cache then users plus n*(p.n*(p.n*p.d)) else 0)) +
      keyWidth p + 2*field p + 29 + plus.toNat + 8*steps p plus n := by
  rw [← costs,← serial_exact cache z]
  exact ((machine p plus).run_space n (serial cache z) t).trans
    ((machine p plus).space_mono le_rfl ht)

theorem concrete (gen : Frodo.KEM.Generator) (plus : Bool) (n a : ℕ) :
    let p : Profile := ⟨.l640,.standard,gen⟩
    dataSize p (users plus n) = users plus n*76928 + 272 ∧
    (machine p plus).states = 77203 + plus.toNat ∧
    steps p plus n = 76930*users plus n + 275 ∧
    (machine p plus).space n a (steps p plus n) =
      3*n + 3*a + 79413 + plus.toNat + 615440*users plus n := by
  intro p
  have k : keyWidth p = 76928 := by
    unfold keyWidth Profile.pkBytes Profile.packedBytes
    rw [show p.n = 640 by rfl,show p.d = 15 by rfl]
  have f : field p = 128 := rfl
  rw [dataSize,state_count,costs,steps,k,f]
  refine ⟨rfl,rfl,?_,?_⟩ <;> omega

/-- A bank-only input can use end of tape to delimit the key fields.
Here the user count need not equal the unary index. -/
def bare (p : Profile) {u : ℕ → ℕ} (hu : Poly u) :
    Uniform (X:=fun n => Fin (u n) → Pub p) (fun _ => sourceInput)
      (fun _ => stream) where
  machine := AppendBits.machine (payload p)
  time n := n + u n*keyWidth p + 2*field p + 19
  polynomial := ((Poly.size.add (hu.mul (Poly.const _))).add (Poly.const _)).add (Poly.const _)
  generates n keys := by
    have h := AppendBits.emits (payload p) (sourceInput keys) n
    rw [key_bits,payload_length] at h
    rw [show n + u n*keyWidth p + 2*field p + 19 =
      n + u n*keyWidth p + 2*(field p+8) + 3 by omega]
    exact h

theorem bare_costs (p : Profile) {u : ℕ → ℕ} (hu : Poly u) (n : ℕ) :
    (bare p hu).machine.states = 2*field p + 19 ∧
    (bare p hu).time n = n + u n*keyWidth p + 2*field p + 19 ∧
    (bare p hu).space n (u n*keyWidth p) =
      11*(n+u n*keyWidth p) + 9*(2*field p+19) + 10 := by
  have hs : (bare p hu).machine.states = 2*field p + 19 := by
    change (payload p).length + 3 = _
    rw [payload_length]
    omega
  have ht : (bare p hu).time n = n + u n*keyWidth p + 2*field p + 19 := rfl
  refine ⟨hs,ht,?_⟩
  unfold Uniform.space Machine.space
  rw [hs,ht,symbolWidth,Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
