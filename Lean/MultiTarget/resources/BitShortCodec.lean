import BitConcrete

/-! One public key per digest block. Commands are two bits each. A tap
consumes the next private response lane in descending order, writing the
work bit at that lane's index. The scratch wire is immediately after the
digest bank. This format spells the entire single-key loader, with the
cursor motion and the boot and tail markers restored by assembly. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

inductive Code where
  | flip | swap | hash | tap

def pairBits : Code → List Bool
  | .flip => [false,false]
  | .swap => [false,true]
  | .hash => [true,false]
  | .tap => [true,true]

def pairCode : Bool → Bool → Code
  | false, false => .flip
  | false, true => .swap
  | true, false => .hash
  | true, true => .tap

def pack (ops : List Code) := ops.flatMap pairBits

/-- The second component counts input bits read, even on an odd length. -/
def unpack : List Bool → Option (List Code) × ℕ
  | [] => (some [],0)
  | [_] => (none,1)
  | a::b::bs =>
    let out := unpack bs
    (out.1.map (pairCode a b :: ·),out.2+2)

theorem inputs (xs : List Bool) : (unpack xs).2 = xs.length := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a::b::xs =>
    rw [unpack]
    exact congrArg (·+2) (inputs xs)

theorem unpack_pack (ops : List Code) :
    unpack (pack ops) = (some ops,2*ops.length) := by
  induction ops with
  | nil => rfl
  | cons c ops ih =>
    rw [pack,List.flatMap_cons,←pack,List.length_cons,Nat.mul_succ]
    cases c <;> simp only [pairBits,List.cons_append,List.nil_append,unpack,ih,pairCode,
      Option.map_some]

theorem pack_length (ops : List Code) : (pack ops).length = 2*ops.length :=
  (inputs _).symm.trans (congrArg Prod.snd (unpack_pack ops))

def commands (p : Profile) : List Code :=
  [.flip,.swap,.flip,.hash] ++ List.replicate (field p) .tap ++ [.hash,.flip,.swap,.flip]

def payload (p : Profile) := pack (commands p)

def dataSize (p : Profile) := keyWidth p + 2*(field p+8)

variable {p : Profile} (v : Pub p) (w : ℕ)

def stream := key v ++ payload p

theorem commands_length (p : Profile) : (commands p).length = field p + 8 := by
  simp only [commands,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem payload_length (p : Profile) : (payload p).length = 2*(field p+8) := by
  rw [payload,pack_length,commands_length]

theorem stream_length : (stream v).length = dataSize p := by
  rw [stream,List.length_append,key_length,payload_length,dataSize]

abbrev Gate (p : Profile) (w : ℕ) := Op p (field p+w+1)

/-- Restore the original projected loader's instruction sequence.
Running out of lanes or leaving lanes unused rejects the input. -/
def unroll : List Code → List (Fin (field p)) → Option (List (Gate p w))
  | [], [] => some []
  | [], _::_ => none
  | .tap::_, [] => none
  | .tap::xs, i::is =>
    (unroll xs is).map (.tap (.inr i) (Fin.castAdd (w+1) i) :: ·)
  | .flip::xs, is =>
    (unroll xs is).map (.localGate (.x (ctrl p w)) :: ·)
  | .swap::xs, is =>
    (unroll xs is).map (.localGate (.swap (initial p 0).1 (request (addr v)) (ctrl p w)) :: ·)
  | .hash::xs, is =>
    (unroll xs is).map (.privateHash :: ·)

theorem unroll_count (cs : List Code) (is : List (Fin (field p))) (xs : List (Gate p w))
    (ok : unroll v w cs is = some xs) : xs.length = cs.length := by
  induction cs generalizing is xs with
  | nil =>
    cases is <;> simp [unroll] at ok
    subst xs
    rfl
  | cons c cs ih =>
    cases c <;> cases is <;> simp only [unroll, Option.map_eq_some_iff] at ok
    all_goals first | contradiction | obtain ⟨ys,hy,rfl⟩ := ok; exact congrArg (·+1) (ih _ _ hy)

theorem taps (is : List (Fin (field p))) (cs : List Code) :
    unroll v w (List.replicate is.length .tap ++ cs) is =
    (unroll v w cs []).map ((is.flatMap fun i =>
        capture (p:=p) (Fin.castAdd (w+1) i) (.inr i)) ++ ·) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,unroll,ih]
    cases unroll v w cs [] <;> rfl

def lanes (p : Profile) := (List.finRange (field p)).reverse

theorem unroll_commands :
    unroll v w (commands p) (lanes p) = some (program (digest v) w) := by
  let back : List Code := [.hash,.flip,.swap,.flip]
  have middle := taps v w (lanes p) back
  have hc : (lanes p).length = field p := by simp [lanes]
  rw [hc] at middle
  rw [row_program,commands,List.append_assoc]
  simp only [List.cons_append,List.nil_append,unroll]
  rw [middle]
  simp only [batchAt,List.append_assoc]
  rfl

def body (bs : List Bool) :=
  (unpack bs).1.bind fun ops => unroll v w ops (lanes p)

theorem body_ok : body v w (payload p) = some (program (digest v) w) := by
  rw [body,payload,unpack_pack]
  exact unroll_commands v w

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short
