import BitShortCodec
import BitUnwire

/-! Decode the block from its bits, without a second copy of the key or
a typed input supplied to the parser. The direct output is a list of
gates. It can also be assembled to the original cursor-based tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short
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

/-- Count bits consumed at the format boundary. This counter counts
the header and two-bit opcodes. It excludes internal operations of the
IETF unpacker and the time to construct the typed representation. -/
def read (p : Profile) (w : ℕ) (bs : List Bool) :
    Option (List (Gate p w)) × ℕ :=
  let r := divide (keyWidth p) bs
  let ops := unpack r.2
  let result := (readKey p r.1).bind fun v => ops.1.bind fun cs =>
    unroll v w cs (lanes p)
  (result,r.1.length + ops.2)

theorem bits_read (p : Profile) (w : ℕ) (bs : List Bool) :
    (read p w bs).2 = bs.length := by
  simp only [read,inputs,divide,List.length_take,List.length_drop]
  omega

variable {p : Profile} (v : Pub p) (w : ℕ)

theorem roundtrip : read p w (stream v) =
    (some (program (digest v) w),dataSize p) := by
  apply Prod.ext
  · simp only [read,stream,divide_eq (key_length v),readKey_key,Option.bind_some]
    exact body_ok v w
  · exact (bits_read _ _ _).trans (stream_length v)

def script (p : Profile) (w : ℕ) (bs : List Bool) :=
  (read p w bs).1.map fun gs => Assembler.script (w:=field p+w) ⟨gs,[],[],0⟩

def expanded (p : Profile) (w : ℕ) (bs : List Bool) :=
  (read p w bs).1.map fun gs => StructPort.stream (w:=field p+w) gs

theorem expanded_eq : expanded p w (stream v) = some (tokens (digest v) w) := by
  rw [expanded,roundtrip]
  rfl

theorem script_eq : script p w (stream v) = some (parse (field p+w) (tokens (digest v) w)) := by
  rw [script,roundtrip,tokens,StructPort.stream,Assembler.parse_emit]
  rfl

theorem instructions : (program (digest v) w).length = field p + 8 := by
  rw [size,one_row]
  rfl

theorem price (d : ℕ) :
    blockPhysical d (program (digest v) w) ≤ field p + (2*localRate (portWidth p)+4) +
      2*queryWork d (Figure5LimitedEncoding.bits p)+1 := by
  rw [primitive_bill,one_row]
  simp only [addr,requestPrice,List.length_cons,List.length_nil,Nat.zero_add,one_mul,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (UniformGate.hash_cost p d)) _) _

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short
