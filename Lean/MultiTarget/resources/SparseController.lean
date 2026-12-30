import SparseMonitor
import SparseTrace
import SparseCompiler
import PublicTest

/-! The number of seed cells in the actual reversible multi-target controller. -/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open QuantumSparseStorage QuantumDecapInstrument.Sequence GHS5
open private Flag.liftGate from SecurityProofs.Quantum.RewindFlag
open scoped Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

variable {X Z R : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]
attribute [local instance 2000] Classical.typeDecidableEq

def weight (i : Z × DB X R) := (encode i.2).val.length

theorem weight_transfer {v : SparseKet X R Z} {n : ℕ} (h : supported n v) :
    Within weight n (asTable v) := fun i hi => h i.1 (encode i.2) hi

theorem represent {v : Ket X R Z} {n : ℕ} (h : Within weight n v) :
    ∃ u : SparseKet X R Z, asTable u = v ∧ supported n u := by
  refine ⟨WithLp.toLp 2 (fun zr => v (zr.1,decode zr.2)), ?_, ?_⟩
  · ext ⟨z,d⟩
    simp [asTable]
  · intro z r hi
    apply h (z,decode r)
    change n < (encode (decode r)).val.length
    rwa [show encode (decode r) = r from decode_injective (decode_encode _)]

theorem read_band (P : Port X R Z) : Band weight (Frame.gRead P) 1 := by
  constructor
  · intro n v h
    obtain ⟨u,rfl,hu⟩ := represent h
    rw [← read_eq]
    exact weight_transfer (sparseRead_supported P u n hu)
  · intro n v h
    obtain ⟨u,rfl,hu⟩ := represent h
    rw [← adjoint_eq]
    exact weight_transfer (sparseRead_supported _ u n hu)

theorem work_band (U : Unitary Z) :
    Band (weight (X:=X) (R:=R)) (Ports.work U) 0 := by
  have aux (V : Unitary Z) (n : ℕ) (v : Ket X R Z) (h : Within weight n v) :
      Within weight (n + 0) (Ports.work V v) := by
    obtain ⟨u,rfl,hu⟩ := represent h
    rw [← work_eq]
    exact weight_transfer (controlled_supported _ hu)
  constructor
  · exact aux U
  · intro n v h
    exact aux U.symm n v h

theorem empty_within (ψ : State Z) :
    Within weight 0 (emptyInit (X:=X) (Y:=R) ψ) := by
  rw [← init_eq]
  exact weight_transfer (init_supported ψ)

attribute [-instance] Classical.typeDecidableEq
section
variable {D M S C : Type} {u c : ℕ}
  [Fintype M] [Nonempty M] [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "J" => Slot u c
local notation "A" => Code u c D M S R C M Z
local notation "Y" => Z ⊕ Option (D × M × S)
attribute [local instance 2000] Classical.typeDecidableEq

theorem realize_valid (V : Transport.View u c D M S R C)
    {a : A} (pair : Transport.Paired a) (l : List J) :
    ValidBranch weight (Transport.realize V a l) := by
  induction pair generalizing l with
  | done => trivial
  | gate U _ ih => exact ⟨work_band U, ih l⟩
  | @lane p f a stable _ ih =>
    rw [Transport.realize, dite_eq_left stable, ValidBranch]
    exact ⟨⟨.refl _, (read_band (seedPort V.tables.pre p)).trans
      (work_band (fixedQuery f V.tables.final))⟩, ih l⟩
  | observe p h ih =>
    rw [Transport.realize, ValidBranch]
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
    · rw [ValidBranch]
      rintro (o|x)
      · trivial
      · exact fun m => ih (some m) l

variable [Fintype C]
variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)
    (s : Slot u c → S) (coins : Exchange.Coins (Slot u c) D M S C) (ct : Slot u c → C)

theorem controller_safe :
    Prepared (recordWeight (right weight) (Y ⊕ M) (Transport.height a))
      (Transport.controller pk fb enc pad a ψ unit paired cap s coins ct).plan := by
  unfold Transport.controller
  exact compiler _ _ _ _ (realize_valid _ paired []) (empty_within ψ)


open Public.Work RewindAmplify

/-- Every prefix of the actual one-pass monitor, including its reverse pass.
No promise about the action of an arbitrary state-preparation extension on
other basis vectors is used. -/
theorem controller_prefix (m : J → M) :
    let ctl := Transport.controller pk fb enc pad a ψ unit paired cap s coins ct
    let w := recordWeight (right (weight (Z:=Z) (X:=D × M × S) (R:=R))) (Y ⊕ M)
      (Transport.height a)
    ∀ xs ys, xs ++ ys = visits ctl.plan →
      ∀ e : Fin (layers m xs).length → Fin (ctl.plan.steps m).length,
      Within (right w) (2 * (q+d)) (Flag.circuit (layers m xs) e
        (prepared (Flag.liftGate ctl.plan.U) (none,ctl.plan.initial))) := by
  intro ctl w xs ys hs e
  have h := monitor_prefix (controller_safe pk fb enc pad a ψ unit paired cap s coins ct)
    m xs ys hs e
  exact fun i hi => h i (by rw [ctl.length]; exact hi)

/-- The flag and all history data are retained in this statement. -/
theorem controller_output (m : J → M) :
    let ctl := Transport.controller pk fb enc pad a ψ unit paired cap s coins ct
    let w := recordWeight (right (weight (Z:=Z) (X:=D × M × S) (R:=R))) (Y ⊕ M)
      (Transport.height a)
    Within (right w) (2 * (q+d)) (prepared
      (Flag.monitorU (ctl.plan.steps m) ctl.plan.U) (none,ctl.plan.initial)) := by
  intro ctl w
  have h := monitor_output (controller_safe pk fb enc pad a ψ unit paired cap s coins ct) m
  exact fun i hi => h i (by rw [ctl.length]; exact hi)

end
end
end Frodo.Security.SeedOnly.SparseDB
