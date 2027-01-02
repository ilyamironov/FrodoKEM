import UniformPrivate
import SeedSwap

/-! A response processor with two answer words of temporary storage.
Inputs are the routed digest and fallback, body, salt and selected address.
The query schedule is independent of the selection tag. The processor
accepts any prior reply register, including a dirty one. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply
open Frodo Figure5Profile Figure5QuantumCPA PrivateCoins Figure5LimitedEncoding
open QuantumPuncture
open QROM (wordXor wordXor_cancel)
open Frodo.KEM (Profile)
open private Figure5LimitedEncoding.outputBytes from SecurityProofs.Quantum.Figure5.LimitedEncoding
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {q u : ℕ}

abbrev Input (p : Profile) :=
  Field p × Field p × Body p × Salt p × Option (Derive p)
abbrev width (p : Profile) := p.secBytes*8
abbrev Buf (p : Profile) := Bits (width p)
abbrev Reg (p : Profile) := Input p × Buf p × Buf p × Buf p

def bitsOf (p : Profile) : Field p ≃ Buf p :=
  (Figure5LimitedEncoding.outputBytes p).symm.trans
    (Equiv.piCongrRight fun _ => Figure5LimitedEncoding.bit.symm)

abbrev vacant (p : Profile) : Buf p := fun _ => false

def keyInput (x : Input p) : Figure5QuantumCPA.Addr p :=
  let m := x.2.2.2.2.elim ((bitsOf p).symm (vacant p)) (fun a => a.2.1)
  .inr (.inl (x.1,m,x.2.2.2.1))

def finishInput (x : Input p) (key : Buf p) : Figure5QuantumCPA.Addr p :=
  let k := if x.2.2.2.2.isSome then (bitsOf p).symm key else x.2.1
  .inr (.inr (x.2.2.1,x.2.2.2.1,k))

inductive Step where
  | key | finish | offset | transfer

def step (h : Tape p) (b : Field p) : Step → Reg p → Reg p
  | .key, (x,k,t,r) => (x,wordXor k (privateCode p (h (keyInput x))),t,r)
  | .finish, (x,k,t,r) => (x,k,wordXor t (privateCode p (h (finishInput x k))),r)
  | .offset, (x,k,t,r) => (x,k,wordXor t (privateCode p b),r)
  | .transfer, (x,k,t,r) => (x,k,t,Equiv.swap (vacant p) t r)

theorem step_twice (h : Tape p) (b : Field p) (s : Step) :
    Function.Involutive (step h b s) := by
  rintro ⟨x,k,t,r⟩
  cases s <;> simp [step]

def program : List Step := [.key,.finish,.offset,.transfer,.offset,.finish,.key]

def run (h : Tape p) (b : Field p) (l : List Step) (z : Reg p) :=
  l.foldl (fun x s => step h b s x) z

theorem reverse (h : Tape p) (b : Field p) (l : List Step) (z : Reg p) :
    run h b l.reverse (run h b l z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons s l ih =>
    simp only [run,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (congrArg (step h b s) (ih _)).trans (step_twice h b s _)

def perm (h : Tape p) (b : Field p) : Equiv.Perm (Reg p) :=
  Function.Involutive.toPerm (run h b program) (fun z => reverse h b program z)

def encode (b r : Field p) : Buf p := wordXor (privateCode p r) (privateCode p b)

theorem encode_inj (b : Field p) : Function.Injective (encode b) := by
  intro r s h
  have e := congrArg (fun a => wordXor a (privateCode p b)) h
  simp only [encode, wordXor_cancel] at e
  exact (privateCode p).injective e

theorem encoded_swap (b y r : Field p) :
    Equiv.swap (vacant p) (encode b y) (encode b r) = encode b (Equiv.swap b y r) := by
  have hz : vacant p = encode b b := by funext i; simp [encode,wordXor,vacant]
  rw [hz]
  simp only [Equiv.swap_apply_def,(encode_inj b).eq_iff]
  split_ifs <;> rfl

def clean (x : Input p) (b r : Field p) : Reg p := (x,vacant p,vacant p,encode b r)

def tables (h : Tape p) (fb : Fin u → Field p) :
    Tables u (Field p) (Field p) (Salt p) (Body p) (Field p) :=
  ⟨fun a => h (.inr (.inl a)),fun a => h (.inr (.inr a)),fb⟩

theorem answer (h : Tape p) (b r : Field p) (f fb : Fin u → Field p) (i : Fin u)
    (ct : Body p) (s : Salt p) (a : Option (Derive p)) :
    let x : Input p := (f i,fb i,ct,s,a)
    let y := SeedOnly.response (tables h fb) f i ct s a
    perm h b (clean x b r) = clean x b (Equiv.swap b y r) := by
  intro x y
  have hx (z : Buf p) : wordXor (vacant p) z = z := by funext j; simp [wordXor,vacant]
  have h₀ (z : Buf p) : wordXor z z = vacant p := by funext j; simp [wordXor,vacant]
  have h₁ (z : Field p) : (bitsOf p).symm (privateCode p z) = z :=
    (bitsOf p).symm_apply_apply z
  have hf : h (finishInput x (privateCode p (h (keyInput x)))) = y := by
    cases a <;> simp [x,y,finishInput,keyInput,h₁,SeedOnly.response,tables]
  change run h b program (clean x b r) = _
  simp only [run,program,List.foldl_cons,List.foldl_nil,step,clean,wordXor_cancel,hx,h₀]
  rw [hf]
  exact congrArg (fun r₀ => (x,vacant p,vacant p,r₀)) (encoded_swap b y r)

/-- Pullback on arbitrary amplitudes. All request data, the selection
tag, and the old reply may be coherent. -/
theorem coherent (h : Tape p) (b r : Field p) (f fb : Fin u → Field p) (i : Fin u)
    (ct : Body p) (s : Salt p) (a : Option (Derive p)) (ψ : State (Reg p)) :
    let x : Input p := (f i,fb i,ct,s,a)
    let y := SeedOnly.response (tables h fb) f i ct s a
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (perm h b) ψ
      (clean x b (Equiv.swap b y r)) = ψ (clean x b r) := by
  intro x y
  change ψ ((perm h b).symm _) = _
  rw [←show perm h b (clean x b r) = _ from answer h b r f fb i ct s a,
    Equiv.symm_apply_apply]

/-- Each private XOR uses the measured reversible (compute, copy, erase)
Horner evaluator on the seeded tape. Both address families are covered. -/
theorem primitive (c : Coins p q) (a : Figure5QuantumCPA.Addr p) (z : Buf p) :
    let r := Horner.measured p (fun i => bit (privateAddr p a i))
      (fun j => (basis p).equivFun (c j)) z 0
    r.1 = (wordXor z (privateCode p (PrivateCoins.eval c a)),0) ∧
    r.2 ≤ queryWork q (bits p) ∧ Horner.scratch p (2*q) ≤ queryWork q (bits p) :=
  Horner.run_checked c a z

def requests : Step → ℕ
  | .key | .finish => 1
  | _ => 0

/-- The address routing tariff is charged four times, including erasure.
The two offsets cost at most one X per bit each. -/
def tariff (w hash route move : ℕ) : Step → ℕ
  | .key | .finish => hash + route
  | .offset => w
  | .transfer => move

theorem count (w hash route move : ℕ) :
    (program.map requests).sum = 4 ∧
    (program.map (tariff w hash route move)).sum = 4*(hash+route)+2*w+move := by
  simp [program,tariff,requests]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply
