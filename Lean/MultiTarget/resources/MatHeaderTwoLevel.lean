import MatHeaderRotate

/-! Factor the inverse one column at a time in an explicit order.
Each pass clears the remaining rows, then corrects the phase at the pivot.
The instruction count includes the phase step even for zero off-diagonal
entries. The local rotations remain exact complex unitaries. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel
open QuantumPuncture
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I : Type} [Fintype I]

/-- Accumulate a column at its pivot. -/
def clearColumn (i : I) : List I → State I → List (Step I)
  | [], x => [rotate i i x]
  | j :: rows, x =>
    let step := rotate i j x
    step :: clearColumn i rows (step.gate x)

theorem clearColumn_length (i : I) (rows : List I) (x : State I) :
    (clearColumn i rows x).length = rows.length + 1 := by
  induction rows generalizing x with
  | nil => rfl
  | cons j rows ih => rw [clearColumn,List.length_cons,ih,List.length_cons]

omit [Fintype I] in
private theorem outside_cons {i j : I} {S : List I} :
    i ∉ j :: S ↔ i ≠ j ∧ i ∉ S := by simp

theorem clearColumn_ok (i : I) (rows : List I) (fresh : i ∉ rows) (x : State I) (unit : ‖x‖ = 1)
    (zero : ∀ k, k ∉ rows → k ≠ i → x k = 0) :
    run (clearColumn i rows x) x = point i ∧
      ∀ k, k ∉ rows → k ≠ i → run (clearColumn i rows x) (point k) = point k := by
  induction rows generalizing x with
  | nil =>
    refine ⟨normalize i x unit (fun k => zero k (by simp)),?_⟩
    exact fun k _ e => (rotate i i x).fixed k e e
  | cons j rows ih =>
    obtain ⟨ne,fi⟩ := outside_cons.mp fresh
    let step := rotate i j x
    have post (k : I) (hk : k ∉ rows) (e : k ≠ i) : step.gate x k = 0 := by
      by_cases h : k = j
      · subst k; exact eliminate i j ne.symm x
      · rw [step.outside x k e h]
        exact zero k (outside_cons.mpr ⟨h,hk⟩) e
    obtain ⟨hit,fixed⟩ := ih fi (step.gate x) ((step.gate.norm_map _).trans unit) post
    refine ⟨hit,?_⟩
    intro k h e
    obtain ⟨d,hk⟩ := outside_cons.mp h
    change run (clearColumn i rows (step.gate x)) (step.gate (point k)) = _
    rw [step.fixed k e d,fixed k hk e]

theorem column (i : I) (S : Finset I) (fresh : i ∉ S) (x : State I) (unit : ‖x‖ = 1)
    (zero : ∀ k, k ∉ S → k ≠ i → x k = 0) :
    ∃ xs : List (Step I), run xs x = point i ∧ xs.length = S.card + 1 ∧
      ∀ k, k ∉ S → k ≠ i → run xs (point k) = point k := by
  obtain ⟨eq,off⟩ := clearColumn_ok i S.toList (by simpa using fresh) x unit (by simpa using zero)
  exact ⟨_,eq,by rw [clearColumn_length,Finset.length_toList],by simpa using off⟩

theorem complete (U : Unitary I) (fix : ∀ i, U (point i) = point i) :
    run [] = U := by
  apply LinearIsometryEquiv.ext
  intro v
  ext i
  have h := U.inner_map_map (point i) v
  rw [fix] at h
  change v i = _
  simpa [point,EuclideanSpace.inner_single_left] using h.symm

/-- Process the prescribed pivots from left to right. After a pass the
remaining unitary fixes the current pivot and all earlier pivots. -/
def splitWith : List I → Unitary I → List (Step I)
  | [], _ => []
  | i :: rows, U =>
    let xs := clearColumn i rows (U.symm (point i))
    xs ++ splitWith rows ((run xs).symm.trans U)

theorem splitWith_ok (rows : List I) (distinct : rows.Nodup) (U : Unitary I)
    (fix : ∀ k, k ∉ rows → U (point k) = point k) :
    run (splitWith rows U) = U := by
  induction rows generalizing U with
  | nil => exact complete U (fun k => fix k (by simp))
  | cons i rows ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp distinct
    let x := U.symm (point i)
    have unit : ‖x‖ = 1 := by simp [x,point]
    have zero (k : I) (hk : k ∉ rows) (ne : k ≠ i) : x k = 0 := by
      have h := U.inner_map_map (point k) x
      rw [fix k (outside_cons.mpr ⟨ne,hk⟩),show U x = point i from U.apply_symm_apply _] at h
      simpa [point,EuclideanSpace.inner_single_left,ne] using h.symm
    let xs := clearColumn i rows x
    obtain ⟨hit,fixed⟩ := clearColumn_ok i rows fresh x unit zero
    let V := (run xs).symm.trans U
    have post (k : I) (hk : k ∉ rows) : V (point k) = point k := by
      change U ((run xs).symm (point k)) = _
      by_cases e : k = i
      · subst k
        have p : (run xs).symm (point i) = x :=
          (run xs).injective (((run xs).apply_symm_apply _).trans hit.symm)
        rw [p]
        exact U.apply_symm_apply _
      · have p : (run xs).symm (point k) = point k :=
          (run xs).injective (((run xs).apply_symm_apply _).trans (fixed k hk e).symm)
        rw [p,fix k (outside_cons.mpr ⟨e,hk⟩)]
    change run (xs ++ splitWith rows V) = U
    apply LinearIsometryEquiv.ext
    intro v
    rw [append,ih nodup V post]
    exact congrArg U ((run xs).symm_apply_apply v)

theorem splitWith_count (rows : List I) (U : Unitary I) :
    2 * (splitWith rows U).length = rows.length * (rows.length + 1) := by
  induction rows generalizing U with
  | nil => rfl
  | cons i rows ih =>
    rw [splitWith,List.length_append,Nat.mul_add,ih,clearColumn_length,List.length_cons]
    ring

theorem splitWith_bound (rows : List I) (U : Unitary I) :
    (splitWith rows U).length ≤ rows.length * rows.length := by
  have h := splitWith_count rows U
  rw [Nat.mul_add,Nat.mul_one] at h
  have le := Nat.le_mul_self rows.length
  omega

theorem reduce (S : Finset I) (U : Unitary I)
    (fix : ∀ k, k ∉ S → U (point k) = point k) :
    ∃ xs : List (Step I), run xs = U ∧ xs.length ≤ S.card * S.card :=
  ⟨_,splitWith_ok S.toList S.nodup_toList U (by simpa using fix),
    by simpa using splitWith_bound S.toList U⟩

def split (U : Unitary I) : List (Step I) := splitWith Finset.univ.toList U

theorem split_ok (U : Unitary I) : run (split U) = U :=
  splitWith_ok Finset.univ.toList Finset.univ.nodup_toList U (by simp)

theorem split_length (U : Unitary I) :
    (split U).length = Fintype.card I * (Fintype.card I + 1) / 2 := by
  have h := splitWith_count Finset.univ.toList U
  rw [Finset.length_toList, Finset.card_univ] at h
  rw [split,←h]
  omega

theorem split_bound (U : Unitary I) :
    (split U).length ≤ Fintype.card I * Fintype.card I := by
  simpa [split] using splitWith_bound Finset.univ.toList U

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel
