import SparseRead

/-! A sparse simulation for coherent reads, their inverses, local work,
deferred measurements and projections onto individual measurement outcomes. -/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumSparseStorage QuantumPuncture QuantumDecapInstrument.Sequence Rewind
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

variable {X R Z : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]

/-- Selecting on a sparse register changes the other wires only. -/
def controlled {B : Type} [Fintype B] (U : B → Unitary Z) : Unitary (Z × B) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm Z B)
  (e.trans (QuantumChallengeCell.act U)).trans e.symm

theorem controlled_supported (U : Register X R → Unitary Z) {q : ℕ} {v : SparseKet X R Z}
    (hv : supported q v) : supported q (controlled U v) := by
  intro z r large
  have hz : (WithLp.toLp 2 fun y => v (y,r) : State Z) = 0 := by
    ext y
    exact hv y r large
  change U r (WithLp.toLp 2 fun y => v (y,r)) z = _
  rw [hz, map_zero]
  rfl

theorem work_eq (U : Unitary Z) (v : SparseKet X R Z) :
    asTable (controlled (fun _ => U) v) = Ports.work U (asTable v) := rfl

/-- A single branch of an instrument. Keep the unnormalized state, so its
squared norm also records the probability of following this branch. -/
inductive Step (X R Z : Type) [Fintype Z] where
  | work (U : Unitary Z)
  | read (P : Port X R Z)
  | undo (P : Port X R Z)
  | record (test : X → R → Bool) (U : Option X → Unitary Z)
  | outcome (test : X → R → Bool) (o : Option X)

def Step.reads : Step X R Z → ℕ
  | .read _ | .undo _ => 1
  | _ => 0

def Step.sparse : Step X R Z → SparseKet X R Z → SparseKet X R Z
  | .work U => controlled (fun _ => U)
  | .read P => sparseRead P
  | .undo P => sparseRead (reversePort P)
  | .record test U => controlled (fun r => U (scan test r.val))
  | .outcome test o => Online.part (fun zr => scan test zr.2.val) o

def selected (test : X → R → Bool) (db : QuantumChallengeCell.DB X R) :=
  QuantumExtract.extraction (fun x => Finset.univ.filter (fun r => test x r = true)) db

theorem scan_eq (test : X → R → Bool) (db : QuantumChallengeCell.DB X R) :
    scan test (encode db).val = selected test db :=
  scan_correct _ _ _ (fun x y => by simp)

def Step.dense : Step X R Z → Ket X R Z → Ket X R Z
  | .work U => Ports.work U
  | .read P => Frame.gRead P
  | .undo P => (Frame.gRead P).symm
  | .record test U => controlled (fun db => U (selected test db))
  | .outcome test o => Online.part (fun zd => selected test zd.2) o

theorem Step.exact (s : Step X R Z) (v : SparseKet X R Z) :
    asTable (s.sparse v) = s.dense (asTable v) := by
  cases s with
  | work U => exact work_eq U v
  | read P => exact read_eq P v
  | undo P => exact adjoint_eq P v
  | record test U =>
    ext ⟨z,d⟩
    change U (scan test (encode d).val) (WithLp.toLp 2 fun y => v (y,encode d)) z =
      U (selected test d) (WithLp.toLp 2 fun y => v (y,encode d)) z
    rw [scan_eq]
  | outcome test o =>
    ext ⟨z,d⟩
    simp only [Step.sparse, Step.dense, asTable, WithLp.equiv_symm_apply, PiLp.toLp_apply,
      Online.part_apply, scan_eq]

theorem Step.support (s : Step X R Z) {v : SparseKet X R Z} {q : ℕ}
    (hv : supported q v) : supported (q+s.reads) (s.sparse v) := by
  cases s with
  | work U => exact controlled_supported _ hv
  | read P => exact sparseRead_supported _ _ _ hv
  | undo P => exact sparseRead_supported _ _ _ hv
  | record test U => exact controlled_supported _ hv
  | outcome test o =>
    intro z r large
    simp [Step.sparse, hv z r large]

def count (xs : List (Step X R Z)) := (xs.map Step.reads).sum

def run (xs : List (Step X R Z)) (v : SparseKet X R Z) :=
  xs.foldl (fun x s => s.sparse x) v

def full (xs : List (Step X R Z)) (v : Ket X R Z) :=
  xs.foldl (fun x s => s.dense x) v

theorem simulate (xs : List (Step X R Z)) (v : SparseKet X R Z) :
    asTable (run xs v) = full xs (asTable v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons s xs ih =>
    change asTable (run xs (s.sparse v)) = full xs (s.dense (asTable v))
    rw [ih, s.exact]

theorem capacity (xs : List (Step X R Z)) {v : SparseKet X R Z} {q : ℕ}
    (hv : supported q v) : supported (q+count xs) (run xs v) := by
  induction xs generalizing v q with
  | nil => exact hv
  | cons s xs ih =>
    have h : count (s::xs) = s.reads + count xs := by simp [count]
    rw [h, ← Nat.add_assoc]
    exact ih (s.support hv)

attribute [-instance] Classical.typeDecidableEq

/-- Every prefix has the same branch probability as the full database.
Both forward and inverse calls are counted. Extraction has zero growth. -/
theorem prefix_bound (xs ys : List (Step X R Z)) (ψ : State Z) {q : ℕ}
    (hq : count (xs ++ ys) ≤ q) :
    supported q (run xs (init ψ)) ∧
      ‖run xs (init ψ)‖^2 = ‖full xs (QuantumChallengeCell.emptyInit ψ)‖^2 := by
  constructor
  · have h : count (xs ++ ys) = count xs + count ys := by simp [count]
    intro z r large
    exact capacity xs (init_supported ψ) z r (by omega)
  · rw [← table_norm (run xs (init ψ)), simulate, init_eq]

section Concrete
variable {D M S C : Type} {u c : ℕ} [Fintype D] [Fintype M] [Nonempty M]
    [Fintype S] [LinearOrder (D × M × S)]
variable (V : Transport.View u c D M S R C)
local notation "A" => D × M × S
attribute [local instance 2000] Classical.typeDecidableEq

theorem fused (p : Port A (R × M) Z) (f : Port (C × S × M) M Z)
    (v : SparseKet A R Z) :
    asTable (run [.read (seedPort V.tables.pre p), .work (fixedQuery f V.tables.final)] v) =
      (Transport.fused V p f).reference (asTable v) := by
  rw [simulate]
  rfl

def matchRow (i : Fin u) (ct : C) (s : S) (x : A) (y : R) : Bool :=
  decide (x.1 = V.pk i ∧ x.2.2 = s ∧ V.enc x.1 x.2.1 y = ct)

/-- This is the exact split of Realize.lean after the forbidden-ciphertext
test. Its seed coordinate is R, while the prekey is stored separately. -/
theorem select_eq (i : Fin u) (ct : C) (s : S) (z : Z)
    (d : QuantumChallengeCell.DB A R) :
    scan (matchRow V i ct s) (encode d).val = Transport.select V i ct s (z,d) := by
  apply scan_correct d _ (GHS5.fibers V.enc (V.pk i) ct s)
  intro x y
  simp only [matchRow, GHS5.fibers, QuantumExtract.fiber, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq, Prod.mk.injEq]
  tauto

theorem count_tests (i : Fin u) (ct : C) (s : S) (z : Z)
    (d : QuantumChallengeCell.DB A R) :
    let result := counted (fun x : A => decide (x.1 = V.pk i ∧ x.2.2 = s))
      (fun x y => decide (V.enc x.1 x.2.1 y = ct)) (encode d).val
    result.1 = Transport.select V i ct s (z,d) ∧ result.2 ≤ (encode d).val.length := by
  intro result
  have h := counted_spec (encode d).val (fun x : A => decide (x.1 = V.pk i ∧ x.2.2 = s))
    (fun x y => decide (V.enc x.1 x.2.1 y = ct))
  refine ⟨h.1.trans ?_, h.2⟩
  rw [← select_eq]
  apply congrArg (fun test => scan test (encode d).val)
  funext x y
  simp [matchRow, Bool.and_assoc]

end Concrete
end
end Frodo.Security.SeedOnly.SparseDB
