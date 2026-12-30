import UniformSource

/-! The strategy is restricted syntactically on every path. In particular,
a gate is either a supported local gate or a query of the common table.
There is no constructor carrying an arbitrary unitary. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}

/-- A path certificate over the game's own syntax. A cursor operation or
a skipped instruction can spend a cycle without emitting a gate. -/
inductive Scheduled (T : Table p) : ℕ → Act p w u → Prop
  | stop (i : Fin (w+1)) :
      Scheduled T 0 (.done (Finset.univ.filter fun z => z.2.2.2 i))
  | delay {k a} : Scheduled T k a → Scheduled T (k+1) a
  | gate {k a} (g : Local (Frame p) (w+1)) :
      Scheduled T k a → Scheduled T (k+1) (.gate (localGate g) a)
  | expand {k a} : Scheduled T k a → Scheduled T (k+1) (.gate ((shared p w).run T) a)
  | transform {k a} : Scheduled T k a → Scheduled T (k+1) (.layer (lane p w) a)
  | observe {k} (i : Fin (w+1)) {a : Wires p w → Act p w u} :
      (∀ z, Scheduled T k (a z)) →
        Scheduled T (k+1) (.observe (fun z => blank p w (z.2.2.2 i)) a)
  | challenge {k j a} : (∀ r, Scheduled T k (a r)) → Scheduled T (k+1) (.challenge j a)
  | decap {k j ct a} : (∀ r, Scheduled T k (a r)) → Scheduled T (k+1) (.decap j ct a)

theorem Scheduled.fit {T : Table p} {k D Q d : ℕ} {a : Act p w u} (ok : Scheduled T k a)
    (hD : k ≤ D) (hQ : k ≤ Q) (hd : k ≤ d) : Parallel.Fits a D Q d := by
  induction ok generalizing D Q d with
  | stop => trivial
  | delay _ ih | gate _ _ ih | expand _ ih => exact ih (by omega) (by omega) (by omega)
  | transform _ ih =>
    rw [Parallel.Fits, lane_count]
    exact ⟨by omega,by omega,ih (by omega) (by omega) (by omega)⟩
  | observe _ _ ih | challenge _ ih =>
    exact fun z => ih z (by omega) (by omega) (by omega)
  | decap _ ih =>
    rw [Parallel.Fits]
    exact ⟨by omega,fun z => ih z (by omega) (by omega) (by omega)⟩

variable [NeZero u]

theorem scheduled_step (T : Table p) (r : Cursors p w u) (op : Opcode p)
    {k : ℕ} {tail : Cursors p w u → Act p w u} (ok : ∀ c, Scheduled T k (tail c)) :
    Scheduled T (k+1) (step T r tail op) := by
  cases op with
  | home | target | left | right | user | flipBit | clear => exact .delay (ok _)
  | x | cx | ccx | had | t | tdg | read | swap => exact .gate _ (ok _)
  | expand => exact .expand (ok _)
  | transform => exact .transform (ok _)
  | observe => exact .observe _ (fun _ => ok _)
  | challenge => exact .challenge (fun _ => ok _)
  | decap | submit => exact .decap (fun _ => ok _)
  | load i =>
    rw [step]
    split
    · exact .gate _ (ok _)
    · exact .delay (ok _)

theorem scheduled_run (T : Table p) (xs : List (Opcode p)) (r : Cursors p w u) :
    Scheduled T xs.length (run T xs r) := by
  induction xs generalizing r with
  | nil => exact .stop r.target
  | cons cmd xs ih =>
    rw [run,List.length_cons]
    split
    · exact .delay (ih _)
    · exact scheduled_step T r cmd ih

namespace Family
variable {users width : ℕ → ℕ} (a : Family p users width)
    (n : ℕ) [NeZero (users n)] (T : Table p) (pk : Fin (users n) → Pub p)

theorem scheduled :
    Scheduled T (a.code n pk).length ((a.strategy n T).play pk) :=
  scheduled_run T _ (start p _ _)

theorem fit_of_le {D Q d : ℕ}
    (hD : a.uniform.time n ≤ D) (hQ : a.uniform.time n ≤ Q) (hd : a.uniform.time n ≤ d) :
    Parallel.Fits ((a.strategy n T).play pk) D Q d := by
  have len := a.uniform.length n pk
  exact (a.scheduled n T pk).fit (len.trans hD) (len.trans hQ) (len.trans hd)

theorem fit :
    Parallel.Fits ((a.strategy n T).play pk) (a.uniform.time n) (a.uniform.time n)
      (a.uniform.time n) :=
  a.fit_of_le n T pk le_rfl le_rfl le_rfl

end Family
end
end Frodo.Security.SeedOnly.UniformGate.Source
