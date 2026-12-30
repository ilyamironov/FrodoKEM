import SparseWidth

/-! Relate dense amplitudes to a finite bank only on the subspace used
during a pass. The sum below describes the encoding map on states. It
is never evaluated by the simulator. -/
namespace Frodo.Security.SeedOnly.Assembly
open QuantumPuncture QuantumPuncture.Rewind SparseDB
open private Rewind.phase_apply from SecurityProofs.Quantum.Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 380000
variable {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}

structure Layout (w : I → ℕ) (B : ℕ) (K : Type) where
  label : I → K
  faithful : ∀ i j, w i ≤ B → w j ≤ B → label i = label j → i = j

def Layout.pack (e : Layout w B K) (v : State I) : State K :=
  WithLp.toLp 2 fun z => ∑ i, if e.label i = z then v i else 0

theorem Layout.at_label (e : Layout w B K) {v : State I} (hv : Within w B v)
    (i : I) (hi : w i ≤ B) : e.pack v (e.label i) = v i := by
  change (∑ j, if e.label j = e.label i then v j else 0) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    split
    next h => exact hv _ (lt_of_not_ge (fun hj => ne (e.faithful j i hj hi h)))
    · rfl
  · simp

theorem Layout.norm (e : Layout w B K) {v : State I} (hv : Within w B v) :
    ‖e.pack v‖^2 = ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : K => ℂ), PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ)]
  let live := Finset.univ.filter (fun i => w i ≤ B)
  have inj : Set.InjOn e.label (↑live) := by
    intro i hi j hj eq
    exact e.faithful i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 eq
  calc
    _ = ∑ z ∈ live.image e.label, ‖e.pack v z‖^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      have zero : e.pack v z = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        split
        next eq =>
          exact hv _ (lt_of_not_ge (fun hi => hz
            (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,eq⟩)))
        · rfl
      simp [zero]
    _ = ∑ i ∈ live, ‖v i‖^2 := by
      rw [Finset.sum_image inj]
      exact Finset.sum_congr rfl fun i hi => by rw [e.at_label hv i (Finset.mem_filter.mp hi).2]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [live] at hi
      simp [hv _ hi]

/-- The source need only provide the coordinate action of the implemented
gate on encodable labels. -/
theorem Layout.expand (e : Layout w B K) (v : State I) :
    e.pack v = ∑ i, EuclideanSpace.single (e.label i) (v i) := by
  ext z
  simp [pack, Pi.single_apply, eq_comm]

theorem Layout.single (e : Layout w B K) (i : I) (z : ℂ) :
    e.pack (EuclideanSpace.single i z) = EuclideanSpace.single (e.label i) z := by
  rw [e.expand, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem Layout.phase (e : Layout w B K) (E : Finset I) (v : State I) :
    e.pack (Rewind.phase E v) = e.pack (keep E v) + e.pack (keep E v) - e.pack v := by
  ext z
  change (∑ i, if e.label i = z then Rewind.phase E v i else 0) =
    (∑ i, if e.label i = z then keep E v i else 0) +
    (∑ i, if e.label i = z then keep E v i else 0) -
    (∑ i, if e.label i = z then v i else 0)
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases f : e.label i = z <;> by_cases g : i ∈ E <;>
    simp [f,keep,Rewind.phase_apply,g]

section Packed
open QuantumChallengeCell QuantumSparseStorage QuantumSparseStorage.SlotGates
open QuantumSparseHadamard Control
variable {M Z Y X R : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
  [Fintype M] [Fintype Y] [Fintype Z] {a b : ℕ}

/-- One bank, with the flag wires added separately by the monitor compiler. -/
def packedLayout (cx : Address X a) (e : R ≃ Word b) (q h : ℕ) :
    Layout (recordWeight (right (weight (X:=X) (R:=R) (Z:=Z)) (Y:=M)) Y h) q
      (Space (M × Z × (TableBits (q+2) a b → Bool)) Y h) where
  label := mapSpace Y (packBase cx e q) h
  faithful := mapSpace_inj Y (packBase_inj cx e q) h
end Packed

end
end Frodo.Security.SeedOnly.Assembly
