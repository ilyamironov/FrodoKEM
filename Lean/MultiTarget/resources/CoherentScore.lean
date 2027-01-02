import StructScore
import StructParts

/-! Combine coherent passes and tests directly at the level of unitaries.
No fixed-gate, program-size or oracle-cost assumption enters this lemma. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open QuantumPuncture QuantumPuncture.Rewind RewindAmplify Assembly
open Control.Structural
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
variable {I J M H Y K : Type} [Fintype I] [Fintype Y] [Fintype K]
    {msg : H → J → M} {n q k d : ℕ}

def reflection (D : Unitary K) (marked : Finset K) : Layer K where
  prepare := (D.trans (phase marked)).trans D.symm
  reference := LinearIsometryEquiv.refl ℂ _
  changed := LinearIsometryEquiv.refl ℂ _
  marked := ∅
  same _ := rfl

def monitor (q : ℕ) (F : Pass → Unitary K) (D : Option ℕ → Unitary K)
    (marked : Finset K) (start : State K) (mode : Public.Mode) : ℝ :=
  let probes := List.ofFn (fun i : Fin q =>
    checkedLayer (F (.pre i.val)) (D (some i.val)) (F (.post i.val)) marked)
  mode.score (find (probes ++ reflection (D none) marked :: backward probes) (F .boot start))

private theorem indexed {A C : Type} (f : Fin q → A) (g : Fin q → C) (R : A → C → Prop)
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

theorem monitor_eq (wt : I → ℕ) (m : J → M) (t : Control.Tree I J M Y H msg)
    (z : Y) (fit : t.Fits n q k) (clock : Control.Structural.Within t d)
    (valid : SparseDB.Valid wt t) (v : State I) (hv : SparseDB.Within wt 0 v)
    (e : Layout (SparseDB.recordWeight wt Y n) (2*q) K)
    (F : Pass → Unitary K) (D : Option ℕ → Unitary K) (marked : Finset K)
    (start : State K) (init : start = e.pack (Control.blank z v n))
    (run : ∀ a, Routed.Ready q a → ImplementsGate e (Control.Structural.play z t n a d) (F a))
    (test : ∀ idx, Detects e (Control.Structural.event m t n idx) (D idx) marked)
    (mode : Public.Mode) :
    monitor q F D marked start mode = Control.Structural.score m t n q d v mode z := by
  have good := SparseDB.build_good z t fit valid
  have eq := Control.Structural.passes z t fit clock
  have inp := SparseDB.blank_within z hv n
  have first := good.1.go 0 _ inp
  rw [← eq.1] at first
  unfold monitor Control.Structural.score
  rw [init,run .boot (Or.inl rfl) _ (live_mono inp (Nat.zero_le _))]
  apply congrArg mode.score
  refine same_find (e:=e) ?_ ?_ first (test none).reflect _ ?_
  · apply indexed
    intro i
    have safe := good.2 i
    have pre := safe.1
    have post := safe.2
    rw [← (eq.2 i).1] at pre
    rw [← (eq.2 i).2] at post
    exact Assembly.checked (x:=Control.Structural.layer m t n d i.val z) pre post
      (run _ (Or.inr ⟨i,Or.inl rfl⟩)) (run _ (Or.inr ⟨i,Or.inr rfl⟩)) (test _)
  · simp
  · intro x
    simp [next,reflection,keep]

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
