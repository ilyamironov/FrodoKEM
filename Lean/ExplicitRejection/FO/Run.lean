import FO.Exact
import FO.Read
import FO.Average

/-!
# Exact execution

The table encoding intertwines each circuit gate, hence an arbitrary finite
program. Taking a workspace marginal at the end recovers a uniform average
over the private functions. At the challenge message only, that function is
overridden by the challenge's actual coins.
-/

noncomputable section
namespace FO

variable {M R W C K : Type} [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [Fintype W]

lemma exact_step (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) (a : Gate M R C K W) (u : (M → R) → Vec W) :
    exactGate E D m (E m (g m)) g H a (pureTable u) =
      pureTable (fun t =>
        let f := Function.update t m (g m)
        rawGate f H (explicitAns E D (E m (g m)) f H) a (u t)) := by
  cases a with
  | localOp _ h => exact row_pure h u
  | coins a => exact gOp_pure m g a u
  | hash a => exact row_pure (readW_iso a H) u
  | decap a => exact dOp_pure E D m g H a u

private lemma exact_exec (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) (s : Program M R C K W) (u : (M → R) → Vec W) :
    execute s (exactGate E D m (E m (g m)) g H) (pureTable u) =
      pureTable (fun t =>
        let f := Function.update t m (g m)
        execute s (rawGate f H (explicitAns E D (E m (g m)) f H)) (u t)) := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih =>
    simp only [execute, List.foldl_cons, exact_step]
    exact ih _

theorem exact_run (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) (s : Program M R C K W) (v : Vec W) (win : W → Prop) :
    mass (cut (fun z => win z.2) (execute s (exactGate E D m (E m (g m)) g H) (blank v))) =
      avg (fun t : M → R =>
        let f := Function.update t m (g m)
        mass (cut win (execute s (rawGate f H (explicitAns E D (E m (g m)) f H)) v))) := by
  rw [← pure_blank, exact_exec, pure_mass]

end FO
