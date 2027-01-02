import PackedPrintWidth

/-! Indexed addresses on a real serialized packet. Addresses are compiled
into cursors, so adding an offset concatenates code and never branches on
all values of a register. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open Gen (copies)
open Streaming.Script (cursor loopTime loopStates)
open QuantumSparseStorage.Reversible
variable {d : ℕ} {Γ : Scope}

abbrev Addr (p : Profile) (u c w : ℕ → ℕ) :=
  ∀ n, Packet p (u n) (c n) → List ℕ → Fin (w n+1)

/-- The bits emitted by an address are the repeated binary encoding of
one increment token. Each instance uses only its own cursor tag. -/
structure Pin (p : Profile) (u c w : ℕ → ℕ) (d : ℕ) (Γ : Scope) where
  wire : Addr p u c w
  index : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ
  ok : ∀ n z ctx, Γ n ctx → index n z ctx = (wire n z ctx).val
  code : ∀ tag : Tag, Streaming.Script (PacketBits p u c) d (fun n z ctx =>
    copies (index n z ctx) (encode (p:=p) [literal tag]))

namespace Pin
variable {j : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ}

def ofCounter (i : Counter (PacketBits p u c) d j)
    (fit : ∀ n z r, Γ n r → j n z r ≤ w n) :
    Pin p u c w d Γ where
  wire n z r := ⟨min (j n z r) (w n), by omega⟩
  index := j
  ok n z r h := (min_eq_left (fit _ _ _ h)).symm
  code opcode := cursor i _

def ofReg (i : Fin d) (fit : ∀ n r, Γ n r → atReg i.val r ≤ w n) : Pin p u c w d Γ :=
  ofCounter (Counter.reg i) (fun n _ r => fit n r)

def const (k : ℕ) (fit : ∀ n, k ≤ w n) : Pin p u c w d Γ where
  wire n _ _ := ⟨k,Nat.lt_succ_of_le (fit n)⟩
  index _ _ _ := k
  ok _ _ _ _ := rfl
  code _ := .fixed _

def zero : Pin p u c w d Γ := const 0 (fun _ => Nat.zero_le _)

def plus (a b : Pin p u c w d Γ)
    (fit : ∀ n z r, Γ n r → a.index n z r + b.index n z r ≤ w n) :
    Pin p u c w d Γ where
  wire n z r := ⟨min (a.index n z r+b.index n z r) (w n),by omega⟩
  index n z r := a.index n z r+b.index n z r
  ok n z r h := (min_eq_left (fit _ _ _ h)).symm
  code opcode := ((a.code opcode).append (b.code opcode)).congr (by intros;exact (copies_add ..).symm)

def charge (a : Pin p u c w d Γ) (opcode : Tag) (n R : ℕ) :=
  (a.code opcode).states + (a.code opcode).time n R

theorem plus_charge (a b : Pin p u c w d Γ) (fit) (opcode : Tag) (n R : ℕ) :
    (a.plus b fit).charge opcode n R = a.charge opcode n R + b.charge opcode n R := by
  change ((a.code opcode).append (b.code opcode)).states +
    ((a.code opcode).time n R+(b.code opcode).time n R) = _
  rw [Streaming.Script.append_states]
  unfold charge
  omega

theorem const_charge (k : ℕ) (fit) (opcode : Tag) (n R : ℕ) :
    (const (p:=p) (u:=u) (c:=c) (w:=w) (d:=d) (Γ:=Γ) k fit).charge opcode n R =
      2*(k*(23+2*portWidth p)+1) := by
  simp only [charge,const,Streaming.Script.fixed_states,Streaming.Script.fixed_time,
    copies,List.length_flatten,List.map_replicate,List.sum_replicate,encoded_size,
    List.length_cons,List.length_nil,smul_eq_mul,zero_add,one_mul,two_mul]

theorem ofCounter_charge (i : Counter (PacketBits p u c) d j) (fit) (opcode : Tag) (n R : ℕ) :
    (ofCounter (w:=w) (Γ:=Γ) i fit).charge opcode n R =
      loopStates (i.program (α:=Bool)).states (23+2*portWidth p+1) +
      loopTime (i.time n R) R (23+2*portWidth p+1) := by
  let x := Streaming.Script.fixed (input:=PacketBits p u c) (d:=d+2) (encode (p:=p) [literal opcode])
  change (forCounter i x).states + (forCounter i x).time n R = _
  rw [Streaming.Script.forCounter_states,Streaming.Script.forCounter_time]
  simp only [x,Streaming.Script.fixed_states,Streaming.Script.fixed_time,encoded_size,
    List.length_cons,List.length_nil,zero_add,one_mul]

private theorem repeat_eq (opcode : Tag) (k : ℕ) :
    copies k (encode (p:=p) [literal opcode]) = encode (p:=p) (List.replicate k (literal opcode)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Nat.add_comm k 1,copies_add,ih]
    simp [copies,encode]

def run (a : Pin p u c w d Γ) (opcode : Tag) (width : Ticker d w) :
    At p u c d Γ (fun n z r => List.replicate (a.wire n z r).val (literal opcode)) where
  bits n z r := copies (a.index n z r) (encode (p:=p) [literal opcode])
  body := a.code opcode
  ticks := w
  clock := width.script
  spec n z r h := by
    rw [a.ok _ _ _ h,List.length_replicate]
    exact ⟨repeat_eq _ _,Nat.le_of_lt_succ (a.wire n z r).isLt⟩

theorem run_meter (a : Pin p u c w d Γ) (opcode : Tag) (width : Ticker d w) (n R : ℕ) :
    (a.run opcode width).meter n R ≤ a.charge opcode n R + width.cap n R := by
  have := width.bound n R
  unfold run Layer.meter charge
  dsimp only
  omega

end Pin
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
