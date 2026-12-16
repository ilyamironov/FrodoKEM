import SecurityProofs.Figure5.ResidualCompile

/-!
Relate the read event on the compiled Figure 5 trace to the public control
tree with a real decapsulation check. Every hidden derivation row corresponds
to a previously issued ciphertext for the same user. The refusal rule
therefore prevents acceptance on a hidden row.
-/
namespace Frodo.Security.Figure5Matching
open Games OracleComp OracleSpec DeferredSampling Figure5Game
open scoped Classical
noncomputable section

variable {PK SK C M R S D K SS X : Type} {u cap : ℕ}
variable [Fintype S] [Nonempty S]

theorem readRisk_le_one (k : Bits → K) (a : Tree C S K) (hid seen : Finset Bits) :
    readRisk k a hid seen ≤ 1 := by
  have avg {Y : Type} [Fintype Y] [Nonempty Y] {f : Y → ℝ} (hf : ∀ y, f y ≤ 1) :
      mean f ≤ 1 := (mean_le _ _ hf).trans_eq (mean_const _)
  induction a generalizing hid seen with
  | stop => exact zero_le_one
  | draw _ _ ih => exact avg fun y => ih y _ _
  | read _ _ ih =>
    simp only [readRisk]
    split
    · exact le_rfl
    · exact ih _ _ _
  | issue _ _ ih =>
    simp only [readRisk]
    apply avg
    intro s
    split
    · exact le_rfl
    · exact ih _ _ _
  | ordinary _ _ ih | reject _ _ _ ih => exact ih _ _

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M] [Fintype SS] [Nonempty SS]

private theorem bridge (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (k : Bits → K) (finalHash : Bits → SS)
    (pub : Fin u → PK) (sk : Fin u → SK) (fb : Fin u → K)
    (row : Row u M S)
    (row_eq : ∀ i m s, w.digest (digest (w.pk (pub i))) ++ w.msg m ++ w.salt s = row i m s)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (hid seen : Finset Bits)
    (inv : ∀ i m s, row i m s ∈ hid →
      (P.encrypt (pub i) m (coins (row i m s)),s) ∈ h.entries i) :
    readRisk k (compile P w digest coins finalHash
      (fun i => (pub i,sk i,pub i,fb i,digest (w.pk (pub i)))) A h) hid seen ≤
      actual row (fun i => P.encrypt (pub i)) (fun i => P.decrypt (sk i)) coins
        (publicFlow P w digest k finalHash pub fb A h) hid seen := by
  induction A using OracleComp.inductionOn generalizing h hid seen with
  | pure | failure => exact le_rfl
  | query_bind i t f ih =>
    rw [compile_query, publicFlow_query]
    rcases i with (n | (⟨⟩|⟨⟩|⟨⟩)) | (⟨⟩|⟨⟩)
    · exact mean_le _ _ fun v => ih v h hid seen inv
    · exact ih (digest t) h hid seen inv
    · simp only [compileStep, publicFlowStep, readRisk, actual]
      split
      · exact le_rfl
      · exact ih _ h hid _ inv
    · exact ih (finalHash t) h hid seen inv
    · simp only [compileStep, publicFlowStep]
      split
      next room =>
        simp only [readRisk, actual, issueRow, row_eq]
        apply mean_le
        intro m
        apply mean_le
        intro s
        by_cases hs : row t m s ∈ seen
        · simp only [hs, true_or, ite_true, le_refl]
        rw [ite_eq_right hs]
        by_cases hh : row t m s ∈ hid
        · rw [ite_eq_left (Or.inr hh)]
          exact (mean_le _ (fun _ => 1) fun _ => readRisk_le_one _ _ _ _).trans_eq (mean_const _)
        rw [ite_eq_right (not_or.mpr ⟨hs,hh⟩)]
        apply mean_le
        intro z
        apply ih
        intro i a b hx
        rcases Finset.mem_insert.mp hx with eq | old
        · obtain ⟨rfl,rfl,rfl⟩ := inj _ _ _ _ _ _ eq
          simp
        · by_cases hi : i = t
          · subst i
            rw [Hist.record_self]
            exact List.mem_cons_of_mem _ (inv _ _ _ old)
          · rw [Hist.record_other _ _ _ _ _ hi]
            exact inv _ _ _ old
      next => exact le_rfl
    · obtain ⟨j,ct⟩ := t
      simp only [compileStep, publicFlowStep]
      split
      next => exact ih none h hid seen inv
      next allowed =>
        simp only [actual, row_eq]
        let m := P.decrypt (sk j) ct.1
        by_cases hh : row j m ct.2 ∈ hid
        · have bad : ct.1 ≠ P.encrypt (pub j) m (coins (row j m ct.2)) := by
            intro eq
            apply allowed
            have logged := inv j m ct.2 hh
            rw [← eq] at logged
            exact logged
          rw [ite_eq_left hh, ite_eq_right bad]
          exact ih _ h hid seen inv
        rw [ite_eq_right hh]
        split
        next =>
          simp only [readRisk]
          rw [ite_eq_right hh]
          split
          next hs =>
            rw [Finset.insert_eq_of_mem hs]
            exact ih _ h hid seen inv
          next => exact readRisk_le_one _ _ _ _
        next => exact ih _ h hid seen inv

/-- For aligned key material and injective derivation rows, the controller's
real check covers every read of an issued row, in either time order. -/
theorem readRisk_le_actual (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (digest : Bits → D) (coins : Bits → R) (k : Bits → K) (finalHash : Bits → SS)
    (pub : Fin u → PK) (sk : Fin u → SK) (fb : Fin u → K)
    (A : OracleComp (Source u D R K SS C S) X)
    (inj : ∀ i m s j n t, w.digest (digest (w.pk (pub i))) ++ w.msg m ++ w.salt s =
      w.digest (digest (w.pk (pub j))) ++ w.msg n ++ w.salt t → i = j ∧ m = n ∧ s = t) :
    readRisk k (compile P w digest coins finalHash
      (fun i => (pub i,sk i,pub i,fb i,digest (w.pk (pub i)))) A
      (Hist.empty : Hist u cap (C × S))) ∅ ∅ ≤
      actual (fun i m s => w.digest (digest (w.pk (pub i))) ++ w.msg m ++ w.salt s)
        (fun i => P.encrypt (pub i)) (fun i => P.decrypt (sk i)) coins
        (publicFlow P w digest k finalHash pub fb A (Hist.empty : Hist u cap (C × S))) ∅ ∅ :=
  bridge P w digest coins k finalHash pub sk fb _ (fun _ _ _ => rfl) inj A _ _ _ (by simp)

end
end Frodo.Security.Figure5Matching
