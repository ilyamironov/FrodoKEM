import CoherentReplayRoute

/-! One reversible layer computes the packed update and a one-hot clock.
Only the active time slot can generate new payload bits. After answering,
all time slots are zero and the answer remains latched. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}

abbrev Cell (p : Profile) (w u c b k : ℕ) := WireBit p w u c k ⊕ Channel p w u b

variable [NeZero u] (d : Public p u c)
def bus (x : State p w u c) (y : Channel p w u b → Bool) :
    Cell p w u c b k → Bool :=
  Sum.elim (encode d k x) y

def chooseTime (op : Opcode p) (j : Channel p w u b) (t : Time b) :
    Expr (Cell p w u c b (k+1)) :=
  both (.var (.inr (.inl t))) (Pulse.extend
    (routeBit d t.2.2.val (phase t.1) j t.2.1.val op))

def keep : Channel p w u b → Expr (Cell p w u c b (k+1))
  | .inl _ => .bit false
  | .inr j => .var (.inr (.inr j))

def layer (op : Opcode p) : Cell p w u c b k → Expr (Cell p w u c b (k+1))
  | .inl a => Pulse.extend (row d op a)
  | .inr j => either (keep j) (both (.var (.inl .on)) (anyOf (chooseTime d op j)))

def update (op : Opcode p) (x : State p w u c) (t : Time b) : Channel p w u b → Bool :=
  match x with
  | .inl (r,s) => signal t.2.2.val (effect op r s (phase t.1) t.2.1.val)
  | .inr _ => coded none b

theorem latch (op : Opcode p) (x : State p w u c) (hx : valid d x) (v : Output p w u) :
    (Net.layer (layer (k:=k) d op)).eval (bus d x (coded v b)) =
      bus d (step d op x) (coded v b) := by
  funext i
  rcases i with a | j
  · simp only [Net.eval,layer,bus,Sum.elim_inl,Pulse.extend_ok,row_ok d op x hx]
  · have zero : (anyOf (chooseTime (k:=k) d op j)).eval (bus d x (coded v b)) = false := by
      rw [← Bool.not_eq_true,any_eval]
      simp [chooseTime,both,Expr.eval,bus,coded]
    simp only [Net.eval,layer,either,both,Expr.eval,zero,Bool.and_false,Bool.or_false]
    cases j <;> rfl

theorem clocked (op : Opcode p) (x : State p w u c) (hx : valid d x) (t : Time b) :
    (Net.layer (layer (k:=k) d op)).eval (bus d x (running t)) =
      bus d (step d op x) (update op x t) := by
  funext i
  rcases i with a | j
  · simp only [Net.eval,layer,bus,Sum.elim_inl,Pulse.extend_ok,row_ok d op x hx]
  · have zero : (keep j).eval (bus (k:=k+1) d x (running t)) = false := by cases j <;> rfl
    simp only [Net.eval,layer,either,both,Expr.eval,zero,Bool.false_or]
    rcases x with ⟨r,s⟩|y
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,any_eval,chooseTime,both,Expr.eval,bus,Sum.elim_inl,Sum.elim_inr,
        running,decide_eq_true_eq,Pulse.extend_ok,encode,live,exists_eq_left,true_and]
      rw [route_ok d r s _ _ _ _ hx]
      rfl
    · cases j <;> simp [bus,encode,frozen,update,coded]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
