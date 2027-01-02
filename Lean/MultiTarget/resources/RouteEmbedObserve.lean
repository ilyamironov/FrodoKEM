import RouteEmbedSave

/-! Source observations write the doubly tagged label required by the
transport and branch lowering passes, at any allocated record index. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Control Control.Structural
open Frodo.KEM (Profile)
open Source Source.Adaptive.Observation
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 115000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] stream
variable {p : Profile} {w u a H d q k : ℕ}

theorem observed_eq (r : Cursors p w u) :
    observed (Record.Sparse.result p w) (Fin.natAdd (Translate.spill p) r.target) =
      Record.Sparse.observe r := by
  funext x
  simp only [observed,Record.Sparse.result,Record.Sparse.observe,Source.Adaptive.Observation.label,
    Translate.reorder,Translate.extend,Equiv.trans_apply,Equiv.coe_fn_mk,Suffix.high]
  rfl

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem observe_atom (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q : ℕ)
    (m : HeaderGate.Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (r : Cursors p w u) (i : Fin d) (cap : d ≤ H) :
    Routed.Atom (w:=Translate.width p w + extra p w a q H k)
      (layout cx q H k m₀ z cap) t T (fun x => cost p w d x ≤ q) (fun x => cost p w d x ≤ q)
      ((save (Record.Sparse.observe r) d i).eval z)
      (stream a q m z (Record.Sparse.result p w)
        (Fin.natAdd (Translate.spill p) r.target) (Fin.castLE cap i)) := by
  rw [←observed_eq r]
  exact save_atom t T cx q m m₀ z _ _ i cap

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
