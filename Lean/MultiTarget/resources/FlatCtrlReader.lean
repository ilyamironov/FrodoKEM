import RoutePlacePrint
import RouteLift

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (missing rule)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d : ℕ} {e f : ∀ j, X j → List ℕ → ℕ}
    {cond₀ : ∀ j, X j → List ℕ → Bool}

/-- Choose a wire number based on a finite test. -/
def chooseWire (t : Read input d cond₀) (a : Counter input d e) (b : Counter input d f) :
    Counter input d (fun j x r => if cond₀ j x r then e j x r else f j x r) :=
  t.branchCounter (body:=fun c j x r => if c then e j x r else f j x r)
    (fun c => by cases c; exact b; exact a)

private def hasB (op : Token p) : Bool :=
  match op.1 with
  | .cx | .ccx => true
  | _ => false

private def hasC (op : Token p) : Bool :=
  match op.1 with
  | .ccx => true
  | _ => false

/-- Change only used wire numbers. Unused offsets are always encoded as zero. -/
def relocate (f : ℕ → ℕ) (g : Instruction (Token p)) : Instruction (Token p) :=
  (f g.1,if hasB g.2.2.2 then f g.2.1 else 0,
    if hasC g.2.2.2 then f g.2.2.1 else 0,g.2.2.2)

theorem relocate_wire {n m : ℕ} (u : Fin (n+1) ↪ Fin (m+1)) (f : ℕ → ℕ)
    (hf : ∀ i, (u i).val = f i.val) (g : Local (Header p) (n+1)) :
    Routed.Joint.Switch.Focus.fields (Placement.wire u g) = relocate f (Routed.Joint.Switch.Focus.fields g) := by
  cases g <;> simp only [Routed.Joint.Switch.Focus.fields,Placement.wire,relocate,Routed.PulseEmit.wireA,
    Routed.PulseEmit.wireB,Routed.PulseEmit.wireC,Routed.PulseEmit.code,hf] <;> rfl

abbrev WireMap (input : ∀ j, X j → List Bool) (d : ℕ)
    (wire : ∀ j, X j → List ℕ → ℕ → ℕ) :=
  ∀ {k : ∀ j, X j → List ℕ → ℕ}, Counter input (d+1) k →
    Counter input (d+1) (fun j x r => wire j x r.tail (k j x r))

private theorem each_one {A B : Type} (xs : List A) (f : A → B) (z : A) :
    (List.ofFn (fun j : Fin xs.length => [f ((xs[j.val]?).getD z)])).flatten = xs.map f := by
  rw [Indexed.by_index xs (fun x => [f x]) z]
  induction xs with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

def relocateReader {v : SequenceAt (Token p) X}
    {wire : ∀ j, X j → List ℕ → ℕ → ℕ} (a : Indexed input d (missing p) v)
    (w : WireMap input d wire) :
    Indexed input d (missing p) (fun j x r => (v j x r).map (relocate (wire j x r))) :=
  let i := w (a.number .a)
  let k := chooseWire (a.tagAt.map hasB) (w (a.number .b)) (Counter.const 0)
  let l := chooseWire (a.tagAt.map hasC) (w (a.number .c)) (Counter.const 0)
  let row := Indexed.single (zero:=missing p) i.weaken k.weaken l.weaken a.tagAt.weaken
  (Indexed.loop a.count row).congr fun j x r _ =>
    each_one (v j x r) (relocate (wire j x r)) (0,0,0,missing p)

open Structural.Control (compileAll)

private theorem raw {n : ℕ} (gs : List (Local (Header p) (n+1))) :
    (compileAll gs).map Routed.Joint.Switch.Focus.fields = (gs.map Routed.Joint.Switch.Focus.fields).flatMap (Routine.Streaming.expand (rule p) (n+1)) := by
  rw [← Routed.Joint.Switch.Focus.fields_controlled]
  unfold Routed.Joint.Switch.controlled
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

def controlledReader {w : ℕ → ℕ}
    {g : ∀ j, X j → List ℕ → List (Local (Header p) (w j+1))}
    (n : Counter input d (fun j _ _ => w j+1))
    (a : Indexed input d (missing p) (fun j x r => (g j x r).map Routed.Joint.Switch.Focus.fields)) :
    Indexed input d (missing p) (fun j x r =>
      (compileAll (compileAll (g j x r))).map Routed.Joint.Switch.Focus.fields) :=
  ((a.compile n (rule p)).compile (n.add (Counter.const 2)) (rule p)).congr (by
    intro j x r _
    rw [raw,raw])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
