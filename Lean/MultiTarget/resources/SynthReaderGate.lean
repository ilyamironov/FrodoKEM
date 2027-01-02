import SynthReaderTemplate
import PulseEmitGate
import BitParser

/-! The indexed binary machine implements the actual assembler.
Every primitive, including the two work/port instructions and both
kinds of oracle call, has its prescribed tag and wire addresses. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w t : ℕ}
open MatrixOracle.Demand.Binary (token encode token_size)
open Assembler (literal instruction)
open Streaming (Instruction)

namespace Gate

def parts : {w : ℕ} → Op p w → Instruction (Token p)
  | 0, _ => (0,0,0,literal .flip)
  | _+1, .localGate a => (Routed.PulseEmit.wireA a,Routed.PulseEmit.wireB a,
      Routed.PulseEmit.wireC a,Routed.PulseEmit.code a)
  | _+1, .shared => (0,0,0,literal .expand)
  | _+1, .privateHash => (0,0,0,literal .hash)
  | _+1, .tap j i => (i.val,0,0,(.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1))
  | _+1, .drive none j i => (i.val,0,0,(.poke,ReplyPin.mask (initial p 0).1 j,(initial p 0).1))
  | _+1, .drive (some k) j i =>
      (i.val,0,0,(.shear,ReplyPin.mask (initial p 0).1 k,ReplyPin.mask (initial p 0).1 j))

def pack (x : Instruction (Token p)) : Directory.Entry Tag :=
  ((x.1,x.2.1,x.2.2.1,x.2.2.2.1),token x.2.2.2)

def entry (op : Op p w) := pack (parts op)

def capacity (p : Profile) (w m t : ℕ) := m + w+t+(23+2*portWidth p)

theorem coordinates (op : Op p w) :
    (parts op).1 ≤ w ∧ (parts op).2.1 ≤ w ∧ (parts op).2.2.1 ≤ w := by
  cases w with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ w =>
    cases op with
    | localGate a =>
      cases a <;> simp only [parts,Routed.PulseEmit.wireA,Routed.PulseEmit.wireB,
        Routed.PulseEmit.wireC] <;> omega
    | drive j _ _ => cases j <;> simp only [parts] <;> omega
    | _ => simp only [parts]; omega

theorem bounded (op : Op p w) (m t : ℕ) : Directory.Bounded (capacity p w m t) (entry op) := by
  obtain ⟨a,b,c⟩ := coordinates op
  have h := ((Fintype.equivFin Tag) (parts op).2.2.2.1).isLt
  have hTag : Fintype.card Tag = 23 := by decide
  simp only [Directory.Bounded,capacity,entry,pack,token_size]
  omega

def move : Tag → Bool
  | .expand | .hash => false
  | _ => true

def fixed (p : Profile) (i : ℕ) :=
  token (literal (p:=p) (match i with
    | 0 => .reset
    | 1 => .incA
    | 2 => .incB
    | 3 => .incC
    | 4 => .boot
    | _ => .tail))

theorem fixed_le (p : Profile) (w m t i : ℕ) : (fixed p i).length ≤ capacity p w m t := by
  unfold fixed
  rw [token_size,capacity]
  exact Nat.le_add_left _ _

def command (x : Instruction (Token p)) :=
  (if move x.2.2.2.1 then Routed.PulseEmit.offsets p x.1 x.2.1 x.2.2.1 else []) ++
    [x.2.2.2,literal .reset]

theorem command_eq (op : Op p (w+1)) : command (parts op) = instruction op := by
  cases op with
  | localGate a => cases a <;> rfl
  | drive j _ _ => cases j <;> rfl
  | _ => rfl

theorem encode_copies (n : ℕ) (x : Token p) :
    (List.replicate n x).flatMap token = Gen.copies n (token x) := by
  rw [List.flatMap_def,List.map_replicate,Gen.copies]

theorem spell (x : Instruction (Token p)) :
    Directory.spell move (fixed p) (pack x).1 (pack x).2 = encode (command x) := by
  simp only [Directory.spell,Directory.cursor,pack,fixed,command,encode,
    Routed.PulseEmit.offsets,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  split <;> simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_assoc,List.nil_append]
  rw [← encode_copies,← encode_copies,← encode_copies]

theorem entry_eq (op : Op p (w+1)) :
    Directory.spell move (fixed p) (entry op).1 (entry op).2 = encode (instruction op) := by
  rw [entry,spell,command_eq]

theorem assembly (xs : List (Op p (w+1))) :
    fixed p 4 ++ ((xs.map entry).flatMap fun e => Directory.spell move (fixed p) e.1 e.2) ++
      (fixed p 0 ++ fixed p 5 ++ fixed p 0) = encode (Assembler.emit (Assembler.Listing.mk xs [] [] 0)) := by
  have e : ((xs.map entry).flatMap fun y => Directory.spell move (fixed p) y.1 y.2) =
      encode (Assembler.ins xs) := by
    rw [List.flatMap_map,Assembler.ins,encode,List.flatMap_assoc]
    simp only [entry_eq,encode]
  rw [e,Assembler.emit]
  change _ = encode (([literal .boot] ++ Assembler.ins xs ++ [literal .reset,literal .tail] ++ []) ++ [literal .reset])
  simp only [encode,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_assoc]
  rfl

end Gate

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
