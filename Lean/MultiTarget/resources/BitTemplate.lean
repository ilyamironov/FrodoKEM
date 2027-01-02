import BitEncoding

/-! Exact form of the assembled full digest row. Two tokens carry the
variable address. The rest of the stream, including all pin indices and
cursor moves, is independent of the public key. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev field (p : Profile) := p.secBytes * 8
variable {p : Profile} (v : Pub p) (w : ℕ)
def digest (i : Fin (field p)) : Location p := .inr (.inl v,i)
def addr : RowID p := .inr (.inl v)

theorem one_row : rows (digest v) = [addr v] := by
  have pos : 0 < field p := Nat.lt_of_succ_le (Nat.le_trans (by decide) (StructPort.hash_wide p))
  have has : addr v ∈ rows (digest v) := covers (digest v) ⟨0,pos⟩
  have all : ∀ r ∈ rows (digest v), r = addr v := by
    intro r hr
    rw [rows,List.mem_dedup,List.mem_map] at hr
    obtain ⟨i,_,rfl⟩ := hr
    rfl
  have nd := rows_nodup (digest v)
  generalize rows (digest v) = rs at *
  cases rs with
  | nil => cases has
  | cons r rs =>
    obtain rfl := all r (by simp)
    cases rs with
    | nil => rfl
    | cons s ss =>
      have hs := all s (by simp)
      simp [hs] at nd

theorem row_program : program (digest v) w =
    batchAt (digest v) w (addr v) (List.finRange (field p)) := by
  have all : targets (digest v) (addr v) = List.finRange (field p) := by
    apply List.filter_eq_self.mpr
    intro i _
    exact decide_eq_true rfl
  rw [program,one_row,gatherAt]
  simp only [List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,all]

/-- The obstruction already holds for one registered key. -/
theorem obstruction (m : Machine (Token p))
    (ok : ∀ v : Pub p, ∃ n x k, m.emits n x k (tokens (digest v) w)) :
    2^(128+8*p.n*p.d) ≤ m.states * 9 := by
  apply atomic_lower (a:=field p) w m
  intro y
  obtain ⟨n,x,k,h⟩ := ok y
  have pos : 0 < field p := Nat.lt_of_succ_le (Nat.le_trans (by decide) (StructPort.hash_wide p))
  exact ⟨n,x,k,digest y,⟨0,pos⟩,h,rfl⟩

open Assembler

def ctrl (p : Profile) (w : ℕ) := Fin.natAdd (field p) (0 : Fin (w+1))
def flip (p : Profile) (w : ℕ) :=
  instruction (p:=p) (w:=field p+w) (.localGate (.x (ctrl p w)))
def seek (p : Profile) (w : ℕ) := move (p:=p) (w:=field p+w) (ctrl p w) 0 0
def front (p : Profile) (w : ℕ) :=
  [literal (p:=p) .boot] ++ flip p w ++ seek p w
def grabs (p : Profile) (w : ℕ) : List (Op p (field p+w+1)) :=
  (List.finRange (field p)).reverse.flatMap fun i =>
    capture (Fin.castAdd (w+1) i) (.inr i)
def middle (p : Profile) (w : ℕ) :=
  let hash := instruction (p:=p) (w:=field p+w) .privateHash
  [literal .reset] ++ flip p w ++ hash ++ ins (grabs p w) ++ hash ++ flip p w ++ seek p w
def last (p : Profile) (w : ℕ) :=
  [literal .reset] ++ flip p w ++ [literal .reset,literal .tail] ++ move (p:=p) (w:=field p+w) 0 0 0

theorem skeleton : tokens (digest v) w =
    front p w ++ [keyToken v] ++ middle p w ++ [keyToken v] ++ last p w := by
  rw [tokens,StructPort.stream,row_program]
  have g : samples (digest v) w (List.finRange (field p)) = grabs p w := rfl
  simp only [emit,batchAt,g,ask,ins,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    instruction,issue,query,addr,front,middle,last,seek,flip,ctrl,segments,
    List.append_nil,List.cons_append,List.nil_append,List.append_assoc]
  rfl

def bound (p : Profile) (w : ℕ) :=
  (3*(field p+w)+6)*(field p+9)*(23+2*portWidth p)

theorem description_bits :
    (encode (tokens (digest v) w)).length ≤ bound p w := by
  rw [encoded_size,bound]
  apply Nat.mul_le_mul_right
  have small := Assembler.emit_le (p:=p) (w:=field p+w) ⟨program (digest v) w,[],[],0⟩
  simp only [Assembler.size,Demand.size,one_row,List.length_cons,List.length_nil,
    List.map_nil,List.sum_nil,Nat.add_zero] at small
  exact small.trans (Nat.mul_le_mul_left _ (by omega))

theorem sections : encode (tokens (digest v) w) =
    (encode (front p w) ++ left p) ++ key v ++
      (right p ++ encode (middle p w) ++ left p) ++ key v ++ (right p ++ encode (last p w)) := by
  simp only [skeleton,encode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,token_wires,List.append_assoc]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
