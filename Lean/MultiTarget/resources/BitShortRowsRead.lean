import BitShortRows

/-! Decode an arbitrary number of field-aligned public keys followed by
one sequence of two-bit commands. No copy of the keys is supplied to
the decoder. It knows the profile, key count, and surplus work width. -/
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

def readKeys (p : Profile) : (u : ℕ) → List Bool → Option (Fin u → Pub p)
  | 0, [] => some Fin.elim0
  | 0, _::_ => none
  | u+1, bs =>
    let r := divide (keyWidth p) bs
    (readKey p r.1).bind fun v => (readKeys p u r.2).map fun tail =>
      Fin.cons (α:=fun _ => Pub p) v tail

variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p) (w : ℕ)

theorem keys_ok : readKeys p u (sourceInput keys) = some keys := by
  induction u with
  | zero =>
    change some Fin.elim0 = some keys
    exact congrArg some (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have eq : sourceInput keys = Binary.key (keys 0) ++
        sourceInput (fun i : Fin n => keys i.succ) := by
      change (List.ofFn (fun i => Binary.key (keys i))).flatten = _
      rw [List.ofFn_succ,List.flatten_cons]
      rfl
    rw [eq,readKeys]
    simp only [divide_eq (key_length _),readKey_key,Option.bind_some,ih,Option.map_some]
    apply congrArg some
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

def stream := sourceInput keys ++ payload p

def dataSize (p : Profile) (u : ℕ) := u*keyWidth p + 2*(field p+8)

theorem key_bits : (sourceInput keys).length = u*keyWidth p := sourceInput_exact keys

theorem stream_length : (stream keys).length = dataSize p u := by
  rw [stream,List.length_append,key_bits,payload_length,dataSize]

/-- This counter tracks bits consumed at the format boundary. It does
not include the internal work of IETF parsing or gate construction. -/
def decode (p : Profile) (u w : ℕ) (bs : List Bool) :
    Option (List (Wide p u w)) × ℕ :=
  let r := divide (u*keyWidth p) bs
  let c := unpack r.2
  let out := (readKeys p u r.1).bind fun ks =>
    c.1.bind fun cs => assemble ks w cs (List.finRange u)
  (out,r.1.length+c.2)

theorem bits_read (p : Profile) (u w : ℕ) (bs : List Bool) :
    (decode p u w bs).2 = bs.length := by
  simp only [decode,inputs,divide,List.length_take,List.length_drop]
  omega

theorem roundtrip : decode p u w (stream keys) =
    (some (Rows.code keys w),dataSize p u) := by
  apply Prod.ext
  · simp only [decode,stream,divide_eq (key_bits keys),keys_ok,Option.bind_some,
      payload,unpack_pack,assemble_commands]
    rfl
  · exact (bits_read _ _ _ _).trans (stream_length keys)

def script (p : Profile) (u w : ℕ) (bs : List Bool) :=
  (decode p u w bs).1.map fun gs => Assembler.script (w:=Rows.slots p u+w) ⟨gs,[],[],0⟩

def expanded (p : Profile) (u w : ℕ) (bs : List Bool) :=
  (decode p u w bs).1.map fun gs => StructPort.stream (w:=Rows.slots p u+w) gs

theorem expanded_eq : expanded p u w (stream keys) = some (Rows.tape keys w) := by
  rw [expanded,roundtrip]
  rfl

theorem script_eq : script p u w (stream keys) =
    some (parse (Rows.slots p u+w) (Rows.tape keys w)) := by
  rw [script,roundtrip,Rows.tape,StructPort.stream,Assembler.parse_emit]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
