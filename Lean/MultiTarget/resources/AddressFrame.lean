import AddressListing
import AddressBinary
import StreamStack

/-! Frame a whole address-wire schedule. The two unary fields are the
probe count and the common signal index. A block uses the bank format
from the register machine, with a true prefix on data bits and a false
terminator. Empty blocks and an empty probe list are permitted. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}

def unpack : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (unpack rest).map fun z => (b::z.1,z.2)
  | _ => none

@[simp] theorem unpack_pack (x r : List Bool) : unpack (pack x ++ r) = some (x,r) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [pack,unpack,ih]

def frame (xs : List (Instr p (w+1))) := pack (encode xs)

def readBlock (p : Profile) (w : ℕ) (bs : List Bool) :
    Option (List (Instr p (w+1)) × List Bool) := do
  let (word,r) ← unpack bs
  let xs ← parse p w word
  return (xs,r)

@[simp] theorem readBlock_frame (xs : List (Instr p (w+1))) (r : List Bool) :
    readBlock p w (frame xs ++ r) = some (xs,r) := by
  simp [readBlock,frame]

def emitProbe (c : Probe p w) := frame c.before ++ frame c.test ++ frame c.oracle

def readProbes (p : Profile) (w : ℕ) : ℕ → List Bool → Option (List (Probe p w) × List Bool)
  | 0, r => some ([],r)
  | n+1, r => do
    let (a,r) ← readBlock p w r
    let (b,r) ← readBlock p w r
    let (c,r) ← readBlock p w r
    let (cs,r) ← readProbes p w n r
    return (⟨a,b,c⟩::cs,r)

@[simp] theorem readProbes_ok (cs : List (Probe p w)) (r : List Bool) :
    readProbes p w cs.length (cs.flatMap emitProbe ++ r) = some (cs,r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [emitProbe,List.append_assoc,readProbes,ih]

def emit (l : Listing p w) :=
  natBits l.probes.length ++ natBits l.signal.val ++ frame l.boot ++
    l.probes.flatMap emitProbe ++ frame l.tail

def readPrefix (p : Profile) (w : ℕ) (raw : List Bool) : Option (Listing p w × List Bool) := do
  let (n,r) ← readNat raw
  let (i,r) ← readNat r
  if h : i < w+1 then
    let (start,r) ← readBlock p w r
    let (probes,r) ← readProbes p w n r
    let (finish,r) ← readBlock p w r
    return (⟨start,probes,finish,⟨i,h⟩⟩,r)
  else none

def read (p : Profile) (w : ℕ) (raw : List Bool) : Option (Listing p w) := do
  let (l,r) ← readPrefix p w raw
  if r.isEmpty then some l else none

@[simp] theorem readPrefix_emit (l : Listing p w) (r : List Bool) :
    readPrefix p w (emit l ++ r) = some (l,r) := by
  simp [emit,readPrefix,List.append_assoc,Nat.le_of_lt_succ l.signal.isLt]

@[simp] theorem read_emit (l : Listing p w) : read p w (emit l) = some l := by
  have h := readPrefix_emit l []
  rw [List.append_nil] at h
  simp [read,h]

def probePayload (c : Probe p w) :=
  (encode c.before).length + (encode c.test).length + (encode c.oracle).length

def payload (l : Listing p w) :=
  (encode l.boot).length + (l.probes.map probePayload).sum + (encode l.tail).length

theorem probes_length (cs : List (Probe p w)) :
    (cs.flatMap emitProbe).length = 2*(cs.map probePayload).sum + 3*cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp only [emitProbe,probePayload,frame,List.length_append,plen,List.map_cons,
      List.sum_cons,List.length_cons]
    omega

theorem emit_length (l : Listing p w) :
    (emit l).length = 2*payload l + 4*l.probes.length + l.signal.val + 4 := by
  simp only [emit,payload,List.length_append,probes_length,frame,plen,natBits,
    List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem emit_le (l : Listing p w) :
    (emit l).length ≤ 2*payload l + 4*l.probes.length + w + 4 := by
  rw [emit_length]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
