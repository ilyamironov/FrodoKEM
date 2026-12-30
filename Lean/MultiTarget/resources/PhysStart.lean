import PhysLayoutInit
import PhysSuffix
import PrepController

/-! Source state preparation on the monitor registers. The subspace
where the database, metadata and answer are blank is invariant under
the source work gates and shared expansion queries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
namespace Suffix
variable {n : ℕ}

theorem append_eq {A : Type} (r t : Bits k) (x y : Core A n) :
    append r x = append t y ↔ x = y ∧ r = t := by
  rcases x with ⟨h,a⟩
  rcases y with ⟨i,b⟩
  simp [append,and_assoc]

theorem initial_eq (p : Profile) (n k : ℕ) :
    initial p (n+k) = append (fun _ : Fin k => false) (initial p n) := by
  simp only [initial, append, concat_zero]

theorem prep {I : Type} [Fintype I] [DecidableEq I] (U : Unitary I) (i : I) :
    prepared U i = U (EuclideanSpace.single i 1) := by
  unfold prepared
  congr 2
  exact Subsingleton.elim _ _


theorem start_slice (h : Tape p) (T : Table p) (xs : List (Translate.Command w))
    (r : Bits k) (z : Wires p w) :
    prepared (gate h T (block (xs.map (push p k)))) (initial p _)
        (append r (Translate.reorder p w z)) =
      if r = (fun _ => false) then
        prepared (Translate.eval T xs) (Source.blank p w false) z else 0 := by
  let j := initial p (width p w)
  let f := fun _ : Fin k => false
  let t : State (Register p (width p w+k)) := EuclideanSpace.single (append f j) (1:ℂ)
  rw [prep,prep,initial_eq p (width p w) k]
  by_cases e : r = f
  · subst r
    have rel (x : Register p (width p w)) :
        t (append f x) = EuclideanSpace.single j (1:ℂ) x := by
      simp [t,append_eq]
    have atSource (z : Wires p w) :
        EuclideanSpace.single j (1:ℂ) (Translate.reorder p w z) =
          EuclideanSpace.single (Source.blank p w false) (1:ℂ) z := by
      unfold j width
      rw [←blank_reorder]
      simp
    rw [ite_eq_left (show f = (fun _ => false) from rfl)]
    exact (program f h T xs _ _ rel _).trans (Translate.whole h T xs _ _ atSource z)
  · have off (x : Register p (width p w)) :
        t (append r x) = (0 : State (Register p (width p w))) x := by
      simp [t,append_eq,e]
    have a := program r h T xs _ _ off (Translate.reorder p w z)
    rw [map_zero] at a
    rw [ite_eq_right e]
    exact a


def axis {I : Type} (i : I) (a : ℂ) := EuclideanSpace.single i a

theorem collect {A Z : Type} [Fintype A] [Fintype Z] (e : Z ≃ Core A n)
    (u : State (Core A (n+k))) (v : State Z)
    (col : ∀ r z, u (append r (e z)) = if r = (fun _ => false) then v z else 0) :
    u = ∑ z, axis (append (fun _ : Fin k => false) (e z)) (v z) := by
  ext b
  obtain ⟨⟨o,x⟩,rfl⟩ := (Equiv.refl (Core A (n+k))).surjective b
  obtain ⟨⟨y,r⟩,rfl⟩ := (@concat n k).surjective x
  obtain ⟨z,hz⟩ := e.surjective (o,y)
  change u (append r (o,y)) = (∑ z, axis (append (fun _ : Fin k => false) (e z)) (v z)) (append r (o,y))
  rw [←hz,col]
  simp [axis,Pi.single_apply,append_eq]
  rw [Finset.sum_eq_single z]
  · simp
  · intro x _ ne
    simp [Ne.symm ne]
  · simp

theorem start_sum (h : Tape p) (T : Table p) (xs : List (Translate.Command w)) (k : ℕ) :
    prepared (gate h T (block (xs.map (push p k)))) (initial p _) =
      ∑ z, axis (append (fun _ : Fin k => false) (Translate.reorder p w z))
        (prepared (Translate.eval T xs) (Source.blank p w false) z) :=
  collect (Translate.reorder p w) _ _ (start_slice h T xs)

end Suffix
section
attribute [local instance 2000] Classical.typeDecidableEq
variable {Z M X R K : Type} [Fintype Z] [Fintype M] [Fintype X] [Fintype R] [Fintype K]

theorem pack_empty {wt : M × Z × DB X R → ℕ} (e : Layout wt k K) (m₀ : M) (v : State Z) :
    e.pack (Branch.put m₀ (emptyInit v)) =
      ∑ z, Suffix.axis (e.label (m₀,z,fun _ => none)) (v z) := by
  rw [Layout.expand]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m₀]
  · apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single (fun _ => none)]
    · simp [Branch.put,emptyInit,Suffix.axis]
    · intro d _ ne
      simp [Branch.put,emptyInit,ne]
    · simp
  · intro m _ ne
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro d _
    simp [Branch.put,ne]
  · simp
end
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem start_correct (cx : Address (Derive p) a) (q k : ℕ) (m₀ : Field p)
    (h : Tape p) (T : Table p) (xs : List (Translate.Command w)) :
    prepared (gate h T (block (xs.map (Suffix.push p (extra p w a q 0 k+1))))) (initial p _) =
    (flat w cx q k m₀).pack (Branch.put m₀
      (emptyInit (prepared (Translate.eval T xs) (Source.blank p w false)))) := by
  rw [Suffix.start_sum]
  refine Eq.trans ?_ (pack_empty (Z:=Wires p w) (X:=Derive p) (R:=Seed p)
    (flat w cx q k m₀) m₀ _).symm
  apply Finset.sum_congr rfl
  intro z _
  rw [flat_label,aux_zero]
  rfl
end
end Frodo.Security.SeedOnly.UniformGate.Physical
