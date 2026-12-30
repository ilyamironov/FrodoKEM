import ControlBranch
import SecurityProofs.Quantum.RewindWork

/-! Growth of the number of occupied database cells under deferred measurement,
branch merging and reversible compilation. The quantity counted by weight
ignores new history and temporary registers. -/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open Rewind.Control
open private Branch.switch Branch.large Branch.liftProbe Branch.request from BranchLower
open private Control.prepare_exists from ControlCompile
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

variable {I Y J M H : Type} [Fintype I] [Fintype Y] {msg : H → J → M}
    {n q k : ℕ} {w : I → ℕ}

def Within (w : I → ℕ) (n : ℕ) (v : State I) := ∀ i, n < w i → v i = 0

structure Band (w : I → ℕ) (U : Unitary I) (k : ℕ) : Prop where
  go : ∀ n v, Within w n v → Within w (n+k) (U v)
  back : ∀ n v, Within w n v → Within w (n+k) (U.symm v)

def right (w : I → ℕ) : Y × I → ℕ := fun x => w x.2

theorem Band.refl (w : I → ℕ) : Band w (LinearIsometryEquiv.refl ℂ _) 0 :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Band.inv {U : Unitary I} (h : Band w U k) : Band w U.symm k := ⟨h.back,h.go⟩

theorem Band.trans {U V : Unitary I} (h : Band w U n) (g : Band w V k) :
    Band w (U.trans V) (n+k) := by
  constructor
  · intro b v hv
    rw [← Nat.add_assoc]
    exact g.go _ _ (h.go _ _ hv)
  · intro b v hv
    rw [Nat.add_comm n, ← Nat.add_assoc]
    exact h.back _ _ (g.back _ _ hv)

theorem Band.mono {U : Unitary I} (h : Band w U n) (le : n ≤ k) : Band w U k :=
  ⟨fun b v hv i hi => h.go b v hv i (by omega), fun b v hv i hi => h.back b v hv i (by omega)⟩

theorem multiplex {u : Y → Unitary I} (h : ∀ y, Band w (u y) k) :
    Band (right w) (act u) k := by
  constructor
  · rintro b v hv ⟨y,i⟩ hi
    exact (h y).go b (row v y) (fun j hj => hv (y,j) hj) i hi
  · rintro b v hv ⟨y,i⟩ hi
    exact (h y).back b (row v y) (fun j hj => hv (y,j) hj) i hi

theorem label_perm (e : Equiv.Perm I) (h : ∀ i, w (e i) = w i) :
    Band w (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e) 0 := by
  constructor
  · intro b v hv i hi
    exact hv (e.symm i) (by rw [← h (e.symm i), Equiv.apply_symm_apply]; exact hi)
  · intro b v hv i hi
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    exact hv (e i) (by rw [h]; exact hi)

def recordWeight (w : I → ℕ) (Y : Type) (n : ℕ) : Space I Y n → ℕ :=
  w ∘ visible I Y n

theorem lift_band {U : Unitary I} (Y : Type) [Fintype Y] (h : Band w U k) (n : ℕ) :
    Band (recordWeight w Y n) (liftGate Y U n) k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change Band (right (recordWeight w Y n)) (act (fun _ : Y => liftGate Y U n)) k
    exact multiplex (fun _ => ih)

theorem record_band (z : Y) (f : I → Y) (n : ℕ) :
    Band (right (recordWeight w Y n)) (record z f n) 0 :=
  label_perm (recordPerm z f n) (fun _ => rfl)

def Safe (w : I → ℕ) (p : Probe I J M) :=
  Band w p.prepare 0 ∧ Band w p.reference 1

theorem merge_safe {p : Y → Line I J M H msg k} (hp : ∀ y, Safe w (p y).probe) :
    Safe (right w) (Line.merge p).probe := by
  exact ⟨multiplex (u := fun y => (p y).probe.prepare) (fun y => (hp y).1),
    multiplex (u := fun y => (p y).probe.reference) (fun y => (hp y).2)⟩

theorem lift_safe {p : Line I J M H msg k} (Y : Type) [Fintype Y] (hp : Safe w p.probe)
    (n : ℕ) : Safe (recordWeight w Y n) (liftLine Y p n).probe := by
  induction n with
  | zero => exact hp
  | succ n ih => exact merge_safe (p := fun _ : Y => liftLine Y p n) (fun _ => ih)

def Good (w : I → ℕ) (s : Script I J M H msg q k) :=
  Band w s.first 0 ∧ ∀ i, Safe w (s.body i).probe

theorem Good.before {s : Script I J M H msg q k} (h : Good w s)
    {U : Unitary I} (g : Band w U 0) : Good w (s.applyGate U) :=
  ⟨g.trans h.1, h.2⟩

theorem Good.cons {s : Script I J M H msg q k} (h : Good w s)
    {p : Line I J M H msg k} (g : Safe w p.probe) : Good w (Script.cons p s) := by
  refine ⟨.refl _, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨g.1, g.2.trans h.1⟩
  · simpa only [Script.cons, Fin.cases_succ] using h.2 j

theorem Good.merge {s : Y → Script I J M H msg q k} (h : ∀ y, Good w (s y)) :
    Good (right w) (Script.merge s) :=
  ⟨multiplex (u := fun y => (s y).first) (fun y => (h y).1),
    fun i => merge_safe (p := fun y => (s y).body i) (fun y => (h y).2 i)⟩

def Valid (w : I → ℕ) : Tree I J M Y H msg → Prop
  | .done _ => True
  | .gate U t => Band w U 0 ∧ Valid w t
  | .split _ t => ∀ y, Valid w (t y)
  | .probe p _ _ t => Safe w p ∧ Valid w t

theorem build_good (z : Y) (t : Tree I J M Y H msg) (fit : t.Fits n q k)
    (h : Valid w t) : Good (recordWeight w Y n) (build z t n q k fit) := by
  induction t generalizing n q with
  | done e =>
    rw [build]
    exact ⟨.refl _, fun _ => ⟨.refl _, (Band.refl _).mono (Nat.zero_le _)⟩⟩
  | gate U t ih =>
    rw [build]
    exact (ih fit h.2).before (lift_band Y h.1 n)
  | split f t ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ n =>
      rw [build]
      exact (Good.merge (fun y => ih y (fit.2 y) (h y))).before (record_band z f n)
  | probe p U s t ih =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ q =>
      rw [build]
      exact (ih fit.2.2 h.2).cons
        (lift_safe (p := (⟨p,U,fit.2.1,s⟩ : Line I J M H msg k)) Y h.1 _)

def ValidBranch (w : I → ℕ) : Branch.Tree I J M Y H msg → Prop
  | .done _ => True
  | .gate U t => Band w U 0 ∧ ValidBranch w t
  | .split _ t => ∀ y, ValidBranch w (t y)
  | .probe p _ _ t => Safe w p ∧ ValidBranch w t
  | .ask _ _ _ _ t => ∀ m, ValidBranch w (t m)

variable [Fintype M]

theorem lower_valid (t : Branch.Tree I J M Y H msg) (blank : M) (h : ValidBranch w t) :
    Valid (right w) (t.lower blank) := by
  induction t with
  | done => trivial
  | gate U t ih =>
    exact ⟨multiplex (u := fun _ : M => U) (fun _ => h.1), ih h.2⟩
  | split f t ih =>
    rw [Branch.Tree.lower, Valid]
    rintro (y|m)
    · exact ih y (h y)
    · trivial
  | probe p U s t ih =>
    exact ⟨⟨multiplex (u := fun _ : M => p.prepare) (fun _ => h.1.1),
      multiplex (u := fun _ : M => p.reference) (fun _ => h.1.2)⟩, ih h.2⟩
  | ask cand ref key same t ih =>
    have swap (a b : M) : Band (right w) (Branch.switch I a b) 0 :=
      label_perm _ (fun _ => rfl)
    rw [Branch.Tree.lower, Valid]
    refine ⟨⟨.refl _, (swap blank ref).mono (Nat.zero_le _)⟩, ?_⟩
    rw [Valid]
    rintro (y|m)
    · trivial
    · exact ⟨swap m blank, ih m (h m)⟩

def Prepared (w : I → ℕ) (P : Public.Plan I J M) :=
  Within w 0 P.input ∧ ∀ p ∈ P.probes, Safe w p

theorem blank_within (z : Y) {ψ : State I} (h : Within w 0 ψ) (n : ℕ) :
    Within (recordWeight w Y n) 0 (blank z ψ n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro ⟨y,i⟩ hi
    change (if y = z then blank z ψ n i else 0) = 0
    split
    · exact ih i hi
    · rfl

theorem script_safe (s : Script I J M H msg q k) (i : I) (ψ : State I) (unit : ‖ψ‖=1)
    (good : Good w s) (input : Within w 0 ψ) :
    Prepared w (s.toCompiled i ψ unit).plan := by
  constructor
  · change Within w 0 (s.first ((Control.prepare_exists i ψ unit).choose
      (EuclideanSpace.single i 1)))
    rw [(Control.prepare_exists i ψ unit).choose_spec]
    exact good.1.go _ _ input
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact good.2 j

theorem compiler [Nonempty M] (t : Branch.Tree I J M Y H msg) (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) (h : ValidBranch w t) (input : Within w 0 ψ) :
    Prepared (recordWeight (right w) (Y ⊕ M) n)
      (Branch.compile t fit ψ unit).plan := by
  have hp (a : M) : Within (right w) 0 (Branch.put a ψ) := by
    rintro ⟨m,i⟩ hi
    change (if m = a then ψ i else 0) = 0
    split
    · exact input i hi
    · rfl
  unfold Branch.compile compile
  exact script_safe _ _ _ _ (build_good _ _ _ (lower_valid t _ h)) (blank_within _ (hp _) _)

end
end Frodo.Security.SeedOnly.SparseDB
