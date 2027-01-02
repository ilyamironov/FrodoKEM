import DirectPrinterDemo

/-! Exact stream length, including the two unary addresses that move
with each measurement, both fixed addresses and all probe padding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Series
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Assembler (ins instruction issue move)

variable (p : Profile) (s : List Kind) (n : ℕ)

def Kind.length (a : ℕ) : Kind → ℕ
  | .expand => 2
  | _ => a+3

theorem preamble {w : ℕ} (x : Fin (w+1)) :
    (ins (s.map (Kind.target p x))).length = (s.map (Kind.length x.val)).sum := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,ins,List.flatMap_cons,← ins,List.length_append,ih,List.map_cons,List.sum_cons]
    cases a <;>
      simp only [Kind.target,Kind.length,instruction,issue,move,List.length_replicate,
        List.length_append,List.length_cons,List.length_nil,Fin.val_zero]

theorem suffix {w : ℕ} (x y : Fin (w+1)) :
    (ins (p:=p) ([Op.localGate (.cx x y)] ++
      (Structural.Control.controlledH y x).map Op.localGate)).length =
      16*(x.val+3)+2*y.val := by
  simp only [Structural.Control.controlledH,Structural.Control.turn,Structural.Control.undo,
    Local.dagger,ins,List.reverse_cons,List.reverse_nil,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,
    instruction,issue,move,List.length_replicate,List.length_append,List.length_cons,List.length_nil,
    Fin.val_zero]
  omega

def baseTokens := (s.map (Kind.length (Source.Translate.spill p))).sum +
  16*(Source.Translate.spill p+3) + 2*Source.Translate.width p n

theorem part_length (j : Fin n) :
    (ins (part p s n j)).length = baseTokens p s n + 2*j.val := by
  rw [part,List.append_assoc,ins,List.flatMap_append,List.length_append,← ins,← ins,
      preamble,suffix]
  simp only [baseTokens,i,r,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Nat.add_zero]
  omega

theorem series_sum (a : ℕ) :
    (List.ofFn fun j : Fin n => a + 2*j.val).sum = n*a + n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.sum_append]
    simp only [Fin.val_castSucc,Fin.val_last,List.sum_singleton,ih, Nat.add_sub_cancel]
    cases n <;> simp only [Nat.zero_sub,Nat.add_sub_cancel] <;> ring

theorem boot_length :
    (ins (listing p s n).boot).length = n*baseTokens p s n + n*(n-1) := by
  unfold listing
  rw [← Direct.Indexed.Program.ins_flatten,List.length_flatten,List.map_map,List.map_ofFn]
  have h : (fun k => (ins (part p s n k)).length) =
      fun k : Fin n => baseTokens p s n + 2*k.val := funext (part_length p s n)
  exact (congrArg (fun a : Fin n → ℕ => (List.ofFn a).sum) h).trans (series_sum _ _)

theorem probe_length {w : ℕ} (q : ℕ) :
    (Assembler.segments (List.replicate q (⟨[],[],[],Fin.last w⟩ : Segment p (w+1)))).length =
      q*(w+6)+2 := by
  simp only [Assembler.segments,List.flatMap_def,List.length_append,List.length_flatten,
    List.map_replicate,List.sum_replicate,Nat.nsmul_eq_mul,Assembler.segment,ins,List.map_nil,List.sum_nil,
    move,Fin.val_last,Fin.val_zero,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  ring

variable {u c : ℕ → ℕ} (sz : Sizes u c)

theorem tokens (z : MatrixOracle.Packet p (u n) (c n)) :
    ((schedule p s sz).words n z).length =
      n*baseTokens p s n+n*(n-1)+(g s n+g s n)*(last p s n+6)+Source.Translate.spill p+4 := by
  rw [emitted,Assembler.emit]
  simp only [List.length_append,List.length_cons,List.length_nil]
  erw [boot_length p s n]
  rw [listing,probe_length]
  simp only [move,ins,List.flatMap_nil,i,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,Fin.val_zero,Fin.val_castAdd,Fin.val_natAdd]
  omega
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Series
