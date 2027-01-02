import StructReadout

/-! A reference evaluation using routed instructions for each clock
tick, path tests, and the blank input. This does not choose an arbitrary
extension of the preparation column. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control.Structural
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k d : ℕ}

variable [Nonempty Y] (m : J → M) (t : Tree I J M Y H msg)

def event (n : ℕ) (i : Option ℕ) : Finset (Space I Y n) :=
  Finset.univ.filter (test m t n i)

def layer (n d j : ℕ) (z : Y) : Layer (Space I Y n) where
  prepare := play z t n (.pre j) d
  reference := play z t n (.post j) d
  changed := play z t n (.post j) d
  marked := event m t n (some j)
  same _ := rfl

def score (n q d : ℕ) (ψ : State I) (mode : Public.Mode) (z : Y) : ℝ :=
  let u := play z t n .boot d (blank z ψ n)
  let cells := List.ofFn fun i : Fin q => layer m t n d i.val z
  mode.score (find (monitorLayers cells (event m t n none)) u)

variable [Nonempty I] (fit : t.Fits n q k) (clock : Within t d)
    (ψ : State I) (unit : ‖ψ‖ = 1)

include clock in
theorem layers_eq (z : Y) :
    (compile t fit ψ unit z).plan.steps m =
      monitorLayers (List.ofFn (fun i : Fin q => layer m t n d i.val z)) (event m t n none) := by
  let s := build z t n q k fit
  change monitorLayers ((List.ofFn (fun i => (s.body i).probe)).map _) s.event = _
  rw [List.map_ofFn]
  have same (i : Fin q) : (s.body i).probe.layer m = layer m t n d i.val z := by
    have eq : ((s.body i).probe.layer m).marked = event m t n (some i.val) := by
      ext x
      simp only [Probe.layer, event, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (readouts m z t fit x).2 i
    have gates := (passes z t fit clock).2 i
    simp only [layer, gates.1, gates.2, ← eq]
    rfl
  have done : s.event = event m t n none := by
    ext x
    simp only [event, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (readouts m z t fit x).1
  exact congrArg₂ monitorLayers (congrArg List.ofFn (funext same)) done

include clock in
theorem score_eq [Fintype J] [Fintype M] [Nonempty M] (mode : Public.Mode) (z : Y) :
    score m t n q d ψ mode z = Hybrid.win (Public.readout (compile t fit ψ unit z).plan m mode) := by
  rw [Public.readout_probability,layers_eq m t fit clock,initialized t fit clock]
  rfl
end
end Frodo.Security.QuantumPuncture.Rewind.Control.Structural
