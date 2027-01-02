import AddressPrintBridgeCost

/-! A unary cursor record for a single X gate. Its computed index appears
twice, once in the payload length and once in the move instructions. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Print.Flip
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open AddressWire.Binary (line encode natBits old)
open MatrixOracle.Demand.Binary (stride token_size encoded_size)
open Assembler (literal)
open private AddressWire.Print.repeat_token from AddressPrintLegacy
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w d : ℕ} {W : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {v : ∀ i, X i → List ℕ → ℕ}

def endBits (p : Profile) :=
  MatrixOracle.Demand.Binary.encode [literal (p:=p) .flip,literal .reset]

def data (p : Profile) (i : ℕ) := reset p ++ Gen.copies i (advance p) ++ endBits p

def gate (p : Profile) (i : Fin (w+1)) : Op p (w+1) := .localGate (.x i)

theorem data_eq (p : Profile) (i : Fin (w+1)) : old (gate p i) = data p i.val := by
  have e : Assembler.instruction (gate p i) =
      (literal .reset :: List.replicate i.val (literal .incA)) ++
        [literal .flip,literal .reset] := by
    simp [gate,Assembler.instruction,Assembler.issue,Assembler.move]
  rw [old,e,data,advance,← AddressWire.Print.repeat_token,endBits,reset]
  simp only [MatrixOracle.Demand.Binary.encode,List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem data_length (p : Profile) (i : Fin (w+1)) :
    (old (gate p i)).length = i.val * stride p + 3*stride p := by
  rw [data_eq,data,List.length_append,List.length_append,copies_length,endBits,reset,advance,
    token_size,token_size,encoded_size]
  simp only [stride,List.length_cons,List.length_nil]
  omega

def body (p : Profile) (c : Counter input d v) :
    Script input d (fun i x r => data p (v i x r)) :=
  ((Script.fixed (reset p)).append (Script.cursor c (advance p))).append (.fixed (endBits p))

variable {pos : ∀ i, X i → List ℕ → Fin (W i+1)}
    (c : Counter input d (fun i x r => (pos i x r).val))

def print (p : Profile) : Script input d (fun i x r => line (Instr.legacy (gate p (pos i x r)))) :=
  (((Script.fixed [true,false]).append (unary p c)).append (body p c)).congr
    (by intro i x r _;rw [line,data_length,data_eq])

theorem cost (p : Profile) (i R s k : ℕ) (h : Bound c i R s k) :
    meter (print (pos:=pos) c p) i R ≤ replyFee (stride p) s k R := by
  have q := cursor_le c (List.replicate (stride p) true) i R s k h
  have u := cursor_le c (advance p) i R s k h
  have ha : (advance p).length = stride p := token_size _
  have hr : (reset p).length = stride p := token_size _
  have hl : (endBits p).length = 2*stride p := encoded_size _
  rw [List.length_replicate] at q
  rw [ha] at u
  rw [print,meter_congr,meter_append,meter_append,meter_fixed,unary,meter_congr,
    meter_append,meter_fixed,body]
  change _ + meter (((Script.fixed (reset p)).append (Script.cursor c (advance p))).append
    (Script.fixed (endBits p))) i R ≤ _
  rw [meter_append,meter_append,meter_fixed,meter_fixed]
  simp only [hr,hl,natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  unfold replyFee
  omega

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Print.Flip
