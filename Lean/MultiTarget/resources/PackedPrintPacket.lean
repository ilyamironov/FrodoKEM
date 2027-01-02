import PackedPrintGates

/-! Data-dependent binary output. A packet branch physically reads the
indexed bit, using the same read-only packet tape as the enclosing script.
Only the selected arm runs. Its finite control and clock cover all three
cases, including end of input. -/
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
open Streaming (Read)
open Streaming.Box (states_bind states_seq delimiterStep inspectStep inspectionCost)
open Layer (fixed)
variable {d : ℕ} {Γ : Scope} {f g : Words p u c}

namespace Layer
variable {j : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ}

private def pick {α : Type} (a b : α) (v : Option Bool) := if v = some true then a else b

def select (i : Counter (PacketBits p u c) d j) (a : Layer d Γ f) (b : Layer d Γ g) :
    Layer d Γ (fun n z r => if (serial true z)[j n z r]? = some true then f n z r else g n z r) where
  bits n z r := pick a.bits b.bits ((serial true z)[j n z r]?) n z r
  body := (Streaming.packetAt true i).branch (body:=pick a.bits b.bits)
    (fun v => by
      unfold pick
      split
      · exact a.body
      · exact b.body)
  ticks n := a.ticks n + b.ticks n
  clock := (a.clock.append b.clock).congr (by intros;exact (List.replicate_add ..).symm)
  spec n z r h := by
    unfold pick
    split
    · obtain ⟨e,k⟩ := a.spec n z r h
      exact ⟨e,k.trans (Nat.le_add_right _ _)⟩
    · obtain ⟨e,k⟩ := b.spec n z r h
      exact ⟨e,k.trans (Nat.le_add_left _ _)⟩

def readPrice (i : Counter (PacketBits p u c) d j) (n R : ℕ) :=
  let k := i.time n R
  (i.program (α:=Bool)).states +
  ((Streaming.Box.loop (α:=Bool) delimiterStep ()).states +
   (Streaming.Box.loop (α:=Bool) inspectStep ()).states) +
  (k + (n+1 + (k+1)*inspectionCost (n+2*k+2+R)))

private theorem sup_bound (x y : ℕ) (f : Option Bool → ℕ)
    (h : ∀ v, f v = pick x y v) : Finset.univ.sup f ≤ x+y := by
  refine Finset.sup_le (fun v _ => ?_)
  rw [h,pick]
  split <;> omega


theorem select_meter (i : Counter (PacketBits p u c) d j) (a : Layer d Γ f)
    (b : Layer d Γ g) (n R : ℕ) :
    (select i a b).meter n R ≤ readPrice i n R + a.meter n R + 2*b.meter n R := by
  let obs := Streaming.packetAt true i
  let arm : ∀ x, Streaming.Script (PacketBits p u c) d (pick a.bits b.bits x) := fun x => by
    unfold pick
    split
    · exact a.body
    · exact b.body
  have t (x : Option Bool) : (arm x).time n R = pick (a.body.time n R) (b.body.time n R) x := by
    cases x with
    | none => rfl
    | some v => cases v <;> rfl
  have ctl : (select i a b).body.states =
      (obs.program (α:=Bool)).states + (b.body.states + (a.body.states + b.body.states)) := by
    change ((obs.program (α:=Bool)).bind (fun v => (arm v).program)).states = _
    rw [states_bind,Fintype.sum_option,Fintype.sum_bool]
    rfl
  have time : (select i a b).body.time n R ≤ obs.time n R + (a.body.time n R+b.body.time n R) :=
    Nat.add_le_add_left (sup_bound _ _ _ t) _
  have aux : (select i a b).clock.states = a.clock.states+b.clock.states :=
    Streaming.Script.append_states _ _
  have dt : (select i a b).clock.time n R = a.clock.time n R+b.clock.time n R := rfl
  have cost : readPrice i n R = (obs.program (α:=Bool)).states + obs.time n R := by
    unfold obs Streaming.packetAt Read.bit readPrice
    dsimp only
    rw [states_seq,states_seq]
  unfold meter
  rw [cost,dt,ctl,aux]
  omega

end Layer
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
