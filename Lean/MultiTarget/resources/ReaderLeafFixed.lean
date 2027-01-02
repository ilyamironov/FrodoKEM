import ReaderLeafBoard
import ReaderControl
import PulseFull

/-! The finite profile tables do not contain the work width, the clock,
the public bank or a live address. Every wire of a selected board is
placed by a certified counter before its instruction is read. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (literal)
variable {p : Profile} {u c w q k d m : ℕ} {X : ℕ → Type}
    {input : ∀ n, X n → Streaming.Box.Bits} {M : ℕ → ℕ}

section Place
variable {e : ∀ n, Fin m ↪ Fin (M n+1)} (a : Streaming.Address input d e)

def placedGate (g : Local (Header p) m) :
    Indexed input d (missing p) (fun n _ _ => [fields (Placement.wire (e n) g)]) := by
  let z := Counter.const (input:=input) (d:=d) 0
  cases g with
  | x i => exact Indexed.single (a.get i) z z (Read.const (literal .flip))
  | cx i j => exact Indexed.single (a.get i) (a.get j) z (Read.const (literal .cx))
  | ccx i j k => exact Indexed.single (a.get i) (a.get j) (a.get k) (Read.const (literal .ccx))
  | had i => exact Indexed.single (a.get i) z z (Read.const (literal .had))
  | t i => exact Indexed.single (a.get i) z z (Read.const (literal .t))
  | tdg i => exact Indexed.single (a.get i) z z (Read.const (literal .tdg))
  | read h i => exact Indexed.single (a.get i) z z (Read.const ((.read,h,(initial p 0).1) : Token p))
  | swap h t i => exact Indexed.single (a.get i) z z (Read.const ((.swap,h,t) : Token p))

def placed (gs : List (Local (Header p) m)) :
    Indexed input d (missing p) (fun n _ _ =>
      (gs.map (Placement.wire (e n))).map fields) := by
  induction gs with
  | nil => exact Indexed.nil
  | cons g gs ih => exact (placedGate a g).append ih

end Place

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def board (w q k : ℕ) (fit : Pulse.Fixed.room p ≤ k)
    (f : Option (Pulse.Fixed.BoardKey p)) : List (RawGate p) :=
  match f with
  | none => []
  | some g => ((Pulse.Fixed.fixedLeafCode w q k fit g).val).map
      (fields (w:=MatrixOracle.slots p + innerWidth p w q k))

variable {W Q K : ℕ → ℕ}

def boardReader (fit : ∀ n, Pulse.Fixed.room p ≤ K n)
    (work : Counter input d (fun n _ _ => W n))
    (clock : Counter input d (fun n _ _ => Q n))
    (signal : Counter input d (fun n _ _ => rawWidth p (W n) (Q n) (K n)))
    {f : ∀ n, X n → List ℕ → Option (Pulse.Fixed.BoardKey p)}
    (which : Read input d f) :
    Indexed input d (missing p) (fun n x r => board (W n) (Q n) (K n) (fit n) (f n x r)) := by
  let addr := Pulse.Fixed.boardAddress work clock signal fit
  refine Indexed.select which
    (arms:=fun b n _ _ => board (W n) (Q n) (K n) (fit n) b) ?_
  intro b
  cases b with
  | none => exact Indexed.nil
  | some b =>
    exact placed (M:=fun n => MatrixOracle.slots p + innerWidth p (W n) (Q n) (K n))
      addr (Pulse.Fixed.gates b)

variable [NeZero u] (z : Packet p u c)

def chosen : Pulse.Output p w u → Option (Pulse.Fixed.BoardKey p)
  | none => none
  | some x => some (Pulse.Fixed.keyOf z (some x))

theorem fixed_eq (fit : Pulse.Fixed.room p ≤ k) (v : Pulse.Output p w u)
    (ok : Pulse.Fixed.isFixed v) :
    board w q k fit (chosen z v) =
      (Pulse.Fixed.realizeCode z w q k fit v ok).val.map
        (fields (w:=MatrixOracle.slots p + innerWidth p w q k)) := by
  rcases v with _|⟨a,r⟩
  · rfl
  · rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
