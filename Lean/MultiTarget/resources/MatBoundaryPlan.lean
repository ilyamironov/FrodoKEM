import MatLocal
import MatBoundary
import MatBoundaryStart

/-! Assemble the semantic monitor on a shared finite register.
The predicate for an event is its image on live labels only. Including
labels outside the occupancy budget would permit collisions with live
labels, since the layout is a bounded embedding. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Physical QuantumPuncture QuantumPuncture.Rewind SparseDB Assembly RewindAmplify
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 6000
set_option maxHeartbeats 450000

variable {I K J M : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
    (e : Layout w B K) (flip : Equiv.Perm K) (m : J → M)

def markedImage (E : Finset I) : Finset K :=
  (E.filter fun i => w i ≤ B).image e.label

theorem markedImage_iff (E : Finset I) (i : I) (hi : w i ≤ B) :
    e.label i ∈ markedImage e E ↔ i ∈ E := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    obtain ⟨hE,hB⟩ := Finset.mem_filter.mp hj
    exact e.faithful j i hB hi eq ▸ hE
  · intro h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨h,hi⟩,rfl⟩

theorem markedImage_test (E : Finset I) :
    BasisTest e E (LinearIsometryEquiv.refl ℂ _) (markedImage e E) := by
  intro i hi z supp
  by_cases hz : z = e.label i
  · subst z
    exact markedImage_iff e E i hi
  · exact (supp (by simp [hz])).elim

theorem initial_ready (k : K) (P : Public.Plan I J M)
    (clear : ∀ i j, flip (e.label i) ≠ e.label j) (safe : Prepared w P) :
    prepared (launch flip k (e.label P.initial) (e.pack P.input)) k = e.pack P.input := by
  refine launch_ok _ _ _ _ ?_ (pack_apart e flip clear _ _)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e.norm (v:=P.input) (fun i hi => safe.1 i (by omega))]
  simp [Public.Plan.input,prepared]

def projectCell (p : Probe I J M) : OpCell K where
  before := buffered e flip p.prepare
  test := LinearIsometryEquiv.refl ℂ _
  ready := markedImage e (p.layer m).marked
  oracle := buffered e flip p.reference

variable (P : Public.Plan I J M) (k : K) (q : ℕ) (len : P.probes.length = q)

def project : LocalPlan K q where
  boot := launch flip k (e.label P.initial) (e.pack P.input)
  cells j := projectCell e flip m (P.probes.get (Fin.cast len.symm j))
  decide := LinearIsometryEquiv.refl ℂ _
  event := markedImage e P.event

private theorem project_list (xs : List (Probe I J M)) (q : ℕ) (len : xs.length = q) :
    List.ofFn (fun j : Fin q => projectCell e flip m (xs.get (Fin.cast len.symm j))) =
      xs.map (projectCell e flip m) := by
  subst q
  change List.ofFn (projectCell e flip m ∘ xs.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem project_ok (extra : Extended e) (clear : ∀ i j, flip (e.label i) ≠ e.label j)
    (safe : Prepared w P) :
    LocalParts e m P k (project e flip m P k q len) := by
  refine ⟨initial_ready e flip k P clear safe,?_,markedImage_test e P.event⟩
  dsimp only [project]
  rw [project_list e flip m P.probes q len]
  suffices ∀ xs : List (Probe I J M), (∀ x ∈ xs, Safe w x) →
      List.Forall₂ (Lines e m) xs (xs.map (projectCell e flip m)) from this _ safe.2
  intro xs all
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have hx := all x List.mem_cons_self
    exact .cons ⟨buffered_gate e extra flip clear _ (hx.1.mono (by decide)),
      buffered_gate e extra flip clear _ (hx.2.mono (by decide)),markedImage_test _ _⟩
      (ih fun y hy => all y (List.mem_cons_of_mem _ hy))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
