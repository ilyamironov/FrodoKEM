import ControlMemory

/-! Compile an adaptive measured tree to a common public reference and a
    family of changed layer lists. Every arm uses the same padded query
    count, with measurements coherently written into a private history.
    Local gates compose into the preceding probe or the preparation. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k : ℕ}

def build (z : Y) : (t : Tree I J M Y H msg) → (n q k : ℕ) → t.Fits n q k →
    Script (Space I Y n) J M H msg q k
  | .done e, n, _, _, _ => Script.finish (liftEvent Y e n)
  | .gate U t, n, q, k, w => Script.applyGate (liftGate Y U n) (build z t n q k w)
  | .split _ _, 0, _, _, w => False.elim ((Nat.lt_irrefl _) w.1)
  | .split f t, n+1, q, k, w =>
    Script.applyGate (record z f n)
      (Script.merge (I := Space I Y n) (Y := Y) fun y => build z (t y) n q k (w.2 y))
  | .probe _ _ _ _, _, 0, _, w => False.elim ((Nat.lt_irrefl _) w.1)
  | .probe p U s t, n, q+1, k, w =>
    Script.cons (liftLine Y (⟨p,U,w.2.1,s⟩ : Line I J M H msg k) n)
      (build z t n q k w.2.2)

theorem build_score (z : Y) (t : Tree I J M Y H msg)
    (fit : t.Fits n q k) (h : H) (ψ : State I) :
    (build z t n q k fit).score h (blank z ψ n) = t.score h ψ := by
  induction t generalizing n q ψ with
  | done e =>
    rw [build, Script.finish_score, blank_mass, Tree.score]
  | gate U t ih =>
    rw [build, Script.gate_score, blank_gate, Tree.score]
    exact ih _ _
  | split f t ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ d =>
      rw [build, Tree.score]
      change (Script.merge (fun y => build z (t y) d q k (fit.2 y))).score h
        (record z f d (wrap z (blank z ψ d))) = _
      rw [Script.merge_score]
      apply Finset.sum_congr rfl
      intro y _
      rw [record_row]
      exact ih y _ _
  | probe p U same t ih =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ r =>
      rw [build, Script.cons_score, blank_line, Tree.score]
      exact ih fit.2.2 _

/-- Use the same orthonormal-extension argument as GHS5.prepare_exists.
    A single public unitary prepares the public input and history, including
    all gates preceding the first monitored layer. -/
private theorem prepare_exists [DecidableEq I] (i : I) (v : State I) (hv : ‖v‖ = 1) :
    ∃ U : Unitary I, U (EuclideanSpace.single i 1) = v := by
  have h : Orthonormal ℂ (({i} : Set I).domRestrict (fun _ => v)) := by
    refine ⟨fun _ => hv, ?_⟩
    intro a b ne
    have eq := (Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm
    exact (ne (Subtype.ext eq)).elim
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [State])
  exact ⟨B.repr.symm,(B.repr_symm_single i).trans (hB i (Set.mem_singleton i))⟩

def Script.toCompiled (s : Script I J M H msg q k) (i : I) (v : State I) (unit : ‖v‖=1) :
    Compiled I J M H msg q k where
  plan := ⟨(prepare_exists i v unit).choose.trans s.first, i, s.event,
    List.ofFn (fun a => (s.body a).probe)⟩
  run h := List.ofFn (fun a => (s.body a).layer h)
  agree := by
    intro h
    simp only [List.map_ofFn]
    rfl
  length := List.length_ofFn
  cost := by
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact (s.body j).bound

theorem Script.toCompiled_score (s : Script I J M H msg q k) (i : I)
    (v : State I) (unit : ‖v‖=1) (h : H) :
    (s.toCompiled i v unit).score h = s.score h v := by
  change QROM.acceptMass s.event (Line.steps s.body h
    (s.first ((prepare_exists i v unit).choose (EuclideanSpace.single i 1)))) = _
  rw [(prepare_exists i v unit).choose_spec]
  rfl

variable [Nonempty I] [Nonempty Y]

/-- The initial history symbol is an input to the compilation proof.
A branch compiler can choose a symbol independent of its work width. -/
def compile (t : Tree I J M Y H msg) {n q k : ℕ} (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) (z : Y := Classical.arbitrary Y) : Compiled (Space I Y n) J M H msg q k :=
  (build z t n q k fit).toCompiled (Classical.arbitrary _) (blank z ψ n)
    ((blank_norm z ψ n).trans unit)

theorem compile_score (t : Tree I J M Y H msg) {n q k : ℕ} (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) (h : H) (z : Y := Classical.arbitrary Y) :
    (compile t fit ψ unit z).score h = t.score h ψ := by
  unfold compile
  exact (Script.toCompiled_score ..).trans (build_score ..)

end
end Frodo.Security.QuantumPuncture.Rewind.Control
