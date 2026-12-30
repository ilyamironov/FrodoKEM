import MonitorEncoding

/-! A correctness criterion for the individual primitives of a probe.
Only their forward action on live states is supplied. The inverse action
is derived from unitarity and the one-cell growth bound. -/
namespace Frodo.Security.SeedOnly.Assembly
open QuantumPuncture QuantumPuncture.Rewind SparseDB RewindAmplify
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
open private Rewind.phase_apply from SecurityProofs.Quantum.Rewind
open private Rewind.survive_append from SecurityProofs.Quantum.Rewind
variable {e : Layout w B K}

def ImplementsGate (e : Layout w B K) (U : Unitary I) (V : Unitary K) :=
  ∀ v, Within w B v → V (e.pack v) = e.pack (U v)

/-- Reversibly exposing a bit on the packed state implements the dense
projector. The final event T is fixed independently of all oracle values. -/
def Detects (e : Layout w B K) (E : Finset I) (U : Unitary K) (T : Finset K) :=
  ∀ v, Within w B v → keep T (U (e.pack v)) = U (e.pack (keep E v))

theorem live_mono {n k : ℕ} {v : State I} (hv : Within w n v) (le : n ≤ k) :
    Within w k v := fun i hi => hv i (by omega)

theorem keep_live {n : ℕ} {v : State I} (hv : Within w n v) (E : Finset I) :
    Within w n (keep E v) := by
  intro i hi
  simp [keep,hv i hi]

theorem phase_live {n : ℕ} {v : State I} (hv : Within w n v) (E : Finset I) :
    Within w n (phase E v) := by
  intro i hi
  simp [Rewind.phase_apply,hv i hi]

theorem undo_gate {U : Unitary I} {V : Unitary K} (ok : ImplementsGate e U V)
    (v : State I) (h : Within w B (U.symm v)) : V.symm (e.pack v) = e.pack (U.symm v) := by
  apply V.injective
  rw [LinearIsometryEquiv.apply_symm_apply,ok _ h,LinearIsometryEquiv.apply_symm_apply]

theorem phase_keep (E : Finset I) (v : State I) : phase E v = keep E v + keep E v - v := by
  ext i
  rw [Rewind.phase_apply]
  by_cases h : i ∈ E <;> simp [keep,h]

theorem Detects.reflect {E : Finset I} {U : Unitary K} {T : Finset K}
    (ok : Detects e E U T) :
    ImplementsGate e (phase E) ((U.trans (phase T)).trans U.symm) := by
  intro v hv
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,phase_keep,
      ok v hv,←map_add,←map_sub,LinearIsometryEquiv.symm_apply_apply,e.phase]

/-- The only test between preparation and reference is the flag write.
The scratch for computing the predicate is cleaned before the next gate. -/
def checkedLayer (A D R : Unitary K) (T : Finset K) : Layer K :=
  ⟨A.trans D, D.symm.trans R, D.symm.trans R, T, by simp⟩

def Step (e : Layout w B K) (x : Layer I) (y : Layer K) : Prop :=
  ∀ n, n+1 ≤ B → ∀ v, Within w n v →
    Within w (n+1) (next x v) ∧ next y (e.pack v) = e.pack (next x v)

theorem checked {x : Layer I} {A D R : Unitary K} {T : Finset K}
    (bp : Band w x.prepare 0) (br : Band w x.reference 1)
    (a : ImplementsGate e x.prepare A) (r : ImplementsGate e x.reference R)
    (d : Detects e x.marked D T) :
    Step e x (checkedLayer A D R T) ∧
    Step e (inverseLayer x) (inverseLayer (checkedLayer A D R T)) := by
  constructor
  · intro n size v hv
    have hp := bp.go n v hv
    have hk := keep_live hp x.marked
    refine ⟨br.go _ _ hk, ?_⟩
    simp only [next,checkedLayer,LinearIsometryEquiv.trans_apply,a v (live_mono hv (by omega)),
      d _ (live_mono hp (by omega)),LinearIsometryEquiv.symm_apply_apply,r _ (live_mono hk (by omega))]
  · intro n size v hv
    have hr := br.back n v hv
    have hk := keep_live hr x.marked
    have hp := bp.back _ _ hk
    refine ⟨hp, ?_⟩
    simp only [next, inverseLayer, checkedLayer, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply,
      undo_gate r v (live_mono hr size), d _ (live_mono hr size),
      LinearIsometryEquiv.symm_apply_apply, undo_gate a _ (live_mono hp size)]

private theorem run_steps {xs : List (Layer I)} {ys : List (Layer K)}
    (h : List.Forall₂ (Step e) xs ys) {n : ℕ} (bound : n + xs.length ≤ B)
    {v : State I} (hv : Within w n v) :
    Within w (n+xs.length) (survivor xs v) ∧
    survivor ys (e.pack v) = e.pack (survivor xs v) := by
  induction h generalizing n v with
  | nil => exact ⟨hv,rfl⟩
  | @cons x y xs ys h _ ih =>
    rw [List.length_cons] at bound
    obtain ⟨live,eq⟩ := h n (by omega) v hv
    have tail := ih (by omega : n+1+xs.length ≤ B) live
    rw [List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega,survivor,survivor,eq]
    exact tail

/-- Match a complete pass by matching each primitive. The output gate
uses the decision predicate only once, as a phase between the sweeps. -/
theorem same_find {xs : List (Layer I)} {ys : List (Layer K)}
    (h : List.Forall₂ (fun x y => Step e x y ∧ Step e (inverseLayer x) (inverseLayer y)) xs ys)
    (bound : 2*xs.length ≤ B) {v : State I} (hv : Within w 0 v)
    {E : Finset I} {V : Unitary K} (decision : ImplementsGate e (phase E) V)
    (middle : Layer K) (act : ∀ z, next middle z = V z) :
    find (ys ++ middle :: backward ys) (e.pack v) = find (monitorLayers xs E) v := by
  have forward : List.Forall₂ (Step e) xs ys := h.imp fun _ _ a => a.1
  have reverse : List.Forall₂ (Step e) (backward xs) (backward ys) := by
    clear forward bound
    induction h with
    | nil => exact .nil
    | @cons x y xs ys a _ ih =>
      simp only [backward,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
      exact List.rel_append ih (.cons a.2 .nil)
  have head := run_steps forward (by omega : 0+xs.length ≤ B) hv
  have turnLive := phase_live head.1 E
  have tail := run_steps reverse (by rw [backward_length];omega : 0+xs.length+(backward xs).length ≤ B) turnLive
  have out : survivor (ys ++ middle :: backward ys) (e.pack v) =
      e.pack (survivor (backward xs) (phase E (survivor xs v))) := by
    rw [Rewind.survive_append,head.2,survivor,act,decision _ (live_mono head.1 (by omega)),tail.2]
  have dense : survivor (monitorLayers xs E) v = survivor (backward xs) (phase E (survivor xs v)) := by
    rw [monitorLayers,Rewind.survive_append,survivor]
    have turn_eq (z : State I) : next (turn E) z = phase E z := by
      ext i
      simp [next, turn, keep]
    rw [turn_eq]
  have m := mass_conservation (ys ++ middle :: backward ys) (e.pack v)
  rw [out, e.norm (live_mono tail.1 (by rw [backward_length];omega)),e.norm (live_mono hv (Nat.zero_le _)),←dense] at m
  exact add_right_cancel (m.trans (mass_conservation (monitorLayers xs E) v).symm)

end
end Frodo.Security.SeedOnly.Assembly
