import SparseCompiler

/-! Every prefix of the flagged one-pass monitor fits the same capacity.
This proof uses the preparation at the designated input only. -/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumPuncture QuantumPuncture.Rewind Rewind.Public Rewind.Public.Work
open QuantumChallengeCell RewindAmplify
open private Flag.liftGate Flag.lift_branch Flag.write Flag.swapMarked
  from SecurityProofs.Quantum.RewindFlag
open private phase_apply phase_symm from SecurityProofs.Quantum.Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 6000
set_option maxHeartbeats 130000

variable {I J M Y : Type} [Fintype I] [Fintype Y] {w : I → ℕ}

private theorem sign_band (E : Finset I) : Band w (phase E) 0 := by
  have f : ∀ n v, Within w n v → Within w (n+0) (phase E v) := by
    intro n v h i hi
    rw [phase_apply, h i hi]
    simp
  exact ⟨f, by rw [phase_symm]; exact f⟩

private theorem flag_band (E : Finset I) (j : Y) :
    Band (right w) (Flag.write E j) 0 :=
  label_perm (Flag.swapMarked E j).symm (fun _ => rfl)

private theorem layer_band (l : Layer I) (j : Y) {a b : ℕ}
    (ha : Band w l.prepare a) (hb : Band w l.reference b) :
    Band (right w) (Flag.step l j) (a+b) := by
  have p := multiplex (u := fun _ : Option Y => l.prepare) (fun _ => ha)
  have r := multiplex (u := fun _ : Option Y => l.reference) (fun _ => hb)
  exact (p.trans (flag_band l.marked j)).trans r

def growth : Visit I J M → ℕ
  | .decision _ => 0
  | _ => 1

def visitOK (w : I → ℕ) : Visit I J M → Prop
  | .forward p | .reverse p => Safe w p
  | .decision _ => True

private theorem visit_band (v : Visit I J M) (m : J → M) (j : Y) (h : visitOK w v) :
    Band (right w) (Flag.step (v.probe.layer m) j) (growth v) := by
  cases v with
  | forward p =>
    exact layer_band ((Visit.forward p).probe.layer m) j (a:=0) (b:=1) h.1 h.2
  | reverse p =>
    exact layer_band ((Visit.reverse p).probe.layer m) j (a:=1) (b:=0) h.2.inv h.1.inv
  | decision E =>
    exact layer_band ((Visit.decision E).probe.layer m) j (a:=0) (b:=0) (sign_band E) (.refl _)

def layers (m : J → M) (vs : List (Visit I J M)) :=
  vs.map (fun v => v.probe.layer m)

theorem circuit_band (vs : List (Visit I J M)) (m : J → M)
    (h : ∀ v ∈ vs, visitOK w v) (e : Fin (layers m vs).length → Y) :
    Band (right w) (Flag.circuit (layers m vs) e) (vs.map growth).sum := by
  induction vs with
  | nil => exact .refl _
  | cons v vs ih =>
    have hh := visit_band v m (e ⟨0, Nat.succ_pos _⟩) (h v List.mem_cons_self)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (fun i => e i.succ)
    rw [List.map_cons, List.sum_cons]
    change Band _ (Flag.circuit (v.probe.layer m :: layers m vs) e) _
    rw [Flag.circuit.eq_2 (v.probe.layer m) (layers m vs) e]
    exact hh.trans ht

variable {P : Plan I J M}

theorem visits_good (h : Prepared w P) : ∀ v ∈ visits P, visitOK w v := by
  intro v hv
  simp only [visits, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hv
  rcases hv with ⟨p,hp,rfl⟩ | rfl | ⟨p,hp,rfl⟩
  · exact h.2 p hp
  · trivial
  · exact h.2 p hp

theorem visits_growth (P : Plan I J M) :
    ((visits P).map growth).sum = 2 * P.probes.length := by
  simp [visits, growth, Function.comp_def, List.map_reverse, two_mul]

section
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq
private theorem begin_within (h : Prepared w P) :
    Within (right w) 0 (prepared (Flag.liftGate P.U) ((none : Option Y),P.initial)) := by
  rintro ⟨o,i⟩ hi
  let v : State (Flag.Joint Y I) := EuclideanSpace.single (none,P.initial) 1
  change Flag.branch (Flag.liftGate P.U v) o i = _
  rw [Flag.lift_branch]
  cases o with
  | none =>
    have eq : Flag.branch v none = EuclideanSpace.single P.initial 1 := by
      ext a
      simp [Flag.branch, v, PiLp.single_apply]
    rw [eq]
    exact h.1 i hi
  | some y =>
    have eq : Flag.branch v (some y) = 0 := by
      ext a
      simp [Flag.branch, v]
    rw [eq, map_zero]
    rfl

end

/-- A prefix can stop after any visit, including the middle phase and
any number of inverse probes. The label map is completely arbitrary. -/
theorem monitor_prefix (h : Prepared w P) (m : J → M)
    (xs ys : List (Visit I J M)) (hs : xs ++ ys = visits P)
    (e : Fin (layers m xs).length → Y) :
    Within (right w) (2 * P.probes.length)
      (Flag.circuit (layers m xs) e (prepared (Flag.liftGate P.U) (none,P.initial))) := by
  have hv : ∀ v ∈ xs, visitOK w v :=
    fun v hv => visits_good h v (hs ▸ List.mem_append_left _ hv)
  have ht := visits_growth P
  rw [← hs, List.map_append, List.sum_append] at ht
  have ok := (circuit_band xs m hv e).go _ _ (begin_within h)
  exact fun i hi => ok i (by omega)

theorem monitor_output (h : Prepared w P) (m : J → M) :
    Within (right w) (2 * P.probes.length)
      (prepared (Flag.monitorU (P.steps m) P.U) (none,P.initial)) := by
  have full (qs : List (Layer I)) (eq : qs = layers m (visits P)) :
      Within (right w) (2 * P.probes.length)
        (prepared (Flag.monitorU qs P.U) (none,P.initial)) := by
    subst qs
    exact monitor_prefix h m (visits P) [] (List.append_nil _) id
  exact full _ (visits_steps P m).symm

end
end Frodo.Security.SeedOnly.SparseDB
