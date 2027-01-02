import StreamScript

/-! Recode a script's output symbols without changing any control
state, work cell, input movement or runtime. This permits separate
data and delimiter symbols inside a composable binary printer. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
noncomputable section
variable {α β S R : Type}

namespace Recode

private def changeAct (f : α → β) (go : S → R) (ret : Option R) (a : Act S α) : Act R β :=
  ⟨(a.next.map go).or ret,a.input,a.work,a.write,a.emit.map f⟩

private theorem mapRun {c : Code S α} {s t : Option S} {i w j v : Tape} {xs : List α} {k : ℕ}
    (h : Run c s i w t j v xs k) (d : Code R β) (f : α → β) (go : S → R) (ret : Option R)
    (ok : ∀ z a b, d (go z) a b = changeAct f go ret (c z a b)) :
    Run d ((s.map go).or ret) i w ((t.map go).or ret) j v (xs.map f) k := by
  induction h with
  | done => exact .done
  | step a eq _ ih =>
    have bits : a.emit.toList.map f = (a.emit.map f).toList := by cases a.emit <;> rfl
    rw [List.map_append,bits]
    exact .step (changeAct f go ret a) (by rw [ok,eq]) ih

def box (a : Box α Unit) (f : α → β) : Box β Unit where
  State := a.State
  finite := a.finite
  start := a.start
  step z i w :=
    let b := a.step z i w
    ⟨b.next,b.input,b.work,b.write,b.emit.map f⟩

theorem box_ok (a : Box α Unit) (f : α → β) {i w j v : Tape} {xs : List α} {k : ℕ}
    (h : a.OK i w () j v xs k) : (box a f).OK i w () j v (xs.map f) k := by
  intro R d go ret ok
  let c : Code a.State α := fun z u v => (a.step z u v).step (a.enter id (fun _ => none))
  obtain ⟨n,le,hr⟩ := h a.State c id (fun _ => none) (by intros;rfl)
  refine ⟨n,le,mapRun hr d f go (ret ()) ?_⟩
  intro z u v
  refine (ok z u v).trans ?_
  simp only [box,c,changeAct,Tick.step,Box.enter]
  cases (a.step z u v).next <;> rfl

end Recode

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {word : ∀ n, X n → List ℕ → List α} {d : ℕ}

def Script.recode (a : Script input d word) (f : α → β) :
    Script input d (fun n x r => (word n x r).map f) where
  program := Recode.box a.program f
  time := a.time
  poly := a.poly
  correct n x ctx r R e h := Recode.box_ok _ _ (a.correct n x ctx r R e h)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
