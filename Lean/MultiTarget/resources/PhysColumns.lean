import UniformBridge
import QAssembler

/-! # Empty pre-probe blocks for the compiled monitor

Local work goes in the initial preparation or in the reference action
of the preceding probe. This applies to all basis inputs, including
deferred histories that never arise in the measured computation. -/
namespace Frodo.Security.SeedOnly.UniformGate.PhysColumns
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open Rewind.Control
open Frodo Figure5Expansion PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 470

open private Branch.large Branch.liftProbe Branch.request from BranchLower

section
variable {I Y J M H : Type} [Fintype I] [Fintype Y] {msg : H → J → M}
    {n q k : ℕ}

def Idle (p : Probe I J M) := ∀ v, p.prepare v = v

def AllIdle (P : Public.Plan I J M) := ∀ p ∈ P.probes, Idle p

private theorem merge_idle {p : Y → Line I J M H msg k}
    (hp : ∀ y, Idle (p y).probe) : Idle (Line.merge p).probe := by
  intro v
  ext ⟨y,i⟩
  change (p y).probe.prepare (row v y) i = _
  rw [hp y]
  rfl

private theorem lift_idle {p : Line I J M H msg k} (Y : Type) [Fintype Y]
    (hp : Idle p.probe) (n : ℕ) : Idle (liftLine Y p n).probe := by
  induction n with
  | zero => exact hp
  | succ n ih => exact merge_idle (p := fun _ : Y => liftLine Y p n) (fun _ => ih)

private def Direct : Tree I J M Y H msg → Prop
  | .done _ => True
  | .gate _ t => Direct t
  | .split _ t => ∀ y, Direct (t y)
  | .probe p _ _ t => Idle p ∧ Direct t

private def Lines (s : Script I J M H msg q k) :=
  ∀ i, Idle (s.body i).probe

private theorem build_direct (z : Y) (t : Tree I J M Y H msg)
    (fit : t.Fits n q k) (h : Direct t) :
    Lines (build z t n q k fit) := by
  induction t generalizing n q with
  | done e =>
    rw [build]
    exact fun _ _ => rfl
  | gate U t ih =>
    rw [build]
    exact ih fit h
  | split f t ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ n =>
      rw [build]
      intro i
      exact merge_idle (p := fun y => (build z (t y) n q k (fit.2 y)).body i)
        (fun y => ih y (fit.2 y) (h y) i)
  | probe p U s t ih =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ q =>
      rw [build]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact lift_idle (p := (⟨p,U,fit.2.1,s⟩ : Line I J M H msg k)) Y h.1 n
      · simp only [Script.cons,Fin.cases_succ]
        exact ih fit.2.2 h.2 j

def DirectBranch : Branch.Tree I J M Y H msg → Prop
  | .done _ => True
  | .gate _ t => DirectBranch t
  | .split _ t => ∀ y, DirectBranch (t y)
  | .probe p _ _ t => Idle p ∧ DirectBranch t
  | .ask _ _ _ _ t => ∀ m, DirectBranch (t m)

variable [Fintype M]

private theorem lower_direct (t : Branch.Tree I J M Y H msg) (blank : M)
    (h : DirectBranch t) : Direct (t.lower blank) := by
  induction t with
  | done => trivial
  | gate U t ih => exact ih h
  | split f t ih =>
    rw [Branch.Tree.lower,Direct]
    rintro (y|m)
    · exact ih y (h y)
    · trivial
  | probe p U s t ih =>
    refine ⟨?_, ih h.2⟩
    intro v
    ext ⟨a,i⟩
    change p.prepare (row v a) i = _
    rw [h.1]
    rfl
  | ask cand ref key same t ih =>
    rw [Branch.Tree.lower,Direct]
    refine ⟨fun _ => rfl,?_⟩
    rw [Direct]
    rintro (y|m)
    · trivial
    · exact ih m (h m)

private theorem all_idle (s : Script I J M H msg q k) (i : I) (ψ : State I)
    (unit : ‖ψ‖=1) (h : Lines s) : AllIdle (s.toCompiled i ψ unit).plan := by
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  exact h j

theorem compiler [Nonempty M] (t : Branch.Tree I J M Y H msg) (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) (h : DirectBranch t) :
    AllIdle (Branch.compile t fit ψ unit).plan := by
  unfold Branch.compile Control.compile
  exact all_idle _ _ _ _ (build_direct _ _ _ (lower_direct t _ h))

end

section
open QuantumDecapInstrument.Sequence GHS5
variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "J" => Slot u c
local notation "A" => Code u c D M S R C M Z
attribute [local instance 2000] Classical.typeDecidableEq

theorem realize (V : Transport.View u c D M S R C)
    {a : A} (pair : Transport.Paired a) (l : List J) :
    DirectBranch (Transport.realize V a l) := by
  induction pair generalizing l with
  | done => trivial
  | gate U _ ih => exact ih l
  | @lane p f a stable _ ih =>
    rw [Transport.realize,dite_eq_left stable,DirectBranch]
    exact ⟨fun _ => rfl,ih l⟩
  | observe p h ih =>
    rw [Transport.realize,DirectBranch]
    rintro (o|x)
    · exact ih o l
    · trivial
  | challenge j h ih =>
    rw [Transport.realize]
    exact ih _ _
  | decap i ct s h ih =>
    rw [Transport.realize]
    split
    · exact ih none l
    · rw [DirectBranch]
      rintro (o|x)
      · trivial
      · exact fun m => ih (some m) l

variable [Fintype C]
theorem controller (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M) (a : A) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)
    (s : J → S) (coins : Exchange.Coins J D M S C) (ct : J → C) :
    AllIdle (Transport.controller pk fb enc pad a ψ unit paired cap s coins ct).plan := by
  unfold Transport.controller
  exact compiler _ _ _ _ (realize _ paired [])

end

section
open RewindAmplify
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {I J M : Type} [Fintype I] {w : I → ℕ} {B v : ℕ} {p : Profile}
    (e : Assembly.Layout w B (Register p (v+1)))
    (h : Tape p) (T : Table p) (m : J → M)
    (idle : Fin (v+1))

theorem direct {U : Unitary I} (hu : ∀ x, U x = x) :
    BasisGate e U (Assembly.gate h T (block [])) := by
  intro i _
  rw [hu,e.single]
  rfl

theorem literal {E : Finset I}
    (correct : ∀ i, w i ≤ B → ((e.label i).2 idle = true ↔ i ∈ E)) :
    BasisTest e E (Assembly.gate h T (block [])) (probeBit p idle) := by
  intro i hi k hk
  have eq : k = e.label i := by
    by_contra ne
    apply hk
    rw [show ∀ x : State (Register p (v+1)), Assembly.gate h T (block []) x = x from fun _ => rfl]
    simp [ne]
  subst k
  rw [probeBit_mem]
  exact correct i hi

variable (off : ∀ i, w i ≤ B → (e.label i).2 idle = false)
    {H : Type} (msg : H → J → M) (k q : ℕ)

include off in
theorem pad :
    BasisMatches e h T m (Line.id : Line I J M H msg k).probe
      (Assembler.cell ⟨[],[],[],idle⟩) := by
  refine ⟨direct e h T (fun _ => rfl),direct e h T (fun _ => rfl),literal e h T idle ?_⟩
  intro i hi
  simp [off i hi,Probe.layer,Line.id]

include off in
theorem padding :
    List.Forall₂ (BasisMatches e h T m)
      (List.ofFn fun _ : Fin q => (Line.id : Line I J M H msg k).probe)
      ((List.replicate q (⟨[],[],[],idle⟩ : Segment p (v+1))).map Assembler.cell) := by
  induction q with
  | zero =>
    rw [List.ofFn_zero,List.replicate_zero,List.map_nil]
    exact .nil
  | succ q ih =>
    rw [List.ofFn_succ,List.replicate_succ,List.map_cons]
    exact .cons (pad e h T m idle off msg k) ih

def Match (x : Probe I J M) (y : Segment p (v+1)) :=
  y.pre = [] ∧
  BasisGate e x.reference (Assembly.gate h T (block y.post)) ∧
  BasisTest e (x.layer m).marked (Assembly.gate h T (block y.test)) (probeBit p y.signal)

theorem matching {xs : List (Probe I J M)} {ys : List (Segment p (v+1))}
    (zero : ∀ x ∈ xs, Idle x)
    (rest : List.Forall₂ (Match e h T m) xs ys) :
    List.Forall₂ (BasisMatches e h T m) xs (ys.map Assembler.cell) := by
  induction rest with
  | nil => exact .nil
  | @cons x y xs ys ok _ ih =>
    rw [List.map_cons]
    refine .cons ⟨?_,ok.2⟩ (ih fun z hz => zero z (List.mem_cons_of_mem _ hz))
    change BasisGate e x.prepare (Assembly.gate h T (block y.pre))
    rw [ok.1]
    exact direct e h T (zero x (List.mem_cons_self ..))

theorem parts (P : Public.Plan I J M) (L : Assembler.Listing p v)
    (zero : AllIdle P)
    (start : prepared (Assembly.gate h T (block L.boot)) (initial p _) = e.pack P.input)
    (matched : List.Forall₂ (Match e h T m) P.probes L.probes)
    (decision : BasisTest e P.event (Assembly.gate h T (block L.tail)) (probeBit p L.signal)) :
    BasisParts e h T m P (parse v (Assembler.emit L)) := by
  rw [Assembler.parse_emit]
  exact ⟨start,matching e h T m zero matched,decision⟩

end
end
end Frodo.Security.SeedOnly.UniformGate.PhysColumns
