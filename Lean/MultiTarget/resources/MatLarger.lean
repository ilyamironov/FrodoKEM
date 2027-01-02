import MatCarry
import MatHeaderExtension

/-! # Reserving clean event-test wires

Each old unitary acts independently on every slice of the new
register. In particular the all-zero slice is preserved for the
initialization and every probe column. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
open Frodo QuantumPuncture QuantumPuncture.Rewind RewindAmplify
open QuantumChallengeCell Assembly Physical Loader
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n : ℕ} {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}

def extendLayout (e : Layout wt B (Register p n)) :
    Layout wt B (Register p (n+1+(n+3))) :=
  ⟨fun i => extend (e.label i), fun i j hi hj h =>
    e.faithful i j hi hj (extend_injective p n h)⟩

private theorem zeros {a b : ℕ} :
    @concat a b (fun _ => false, fun _ => false) = fun _ => false := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=a) (n:=b)).surjective i
  cases j <;> simp [concat]

theorem extend_initial (p : Profile) (n : ℕ) :
    extend (initial p n) = initial p (n+1+(n+3)) := by
  simp only [extend,Suffix.append,initial,zeros]

private abbrev Extra (n : ℕ) := Bits (n+3) × Bits 1
private def blankExtra (n : ℕ) : Extra n := (fun _ => false, fun _ => false)

private def joinBits (p : Profile) (n k : ℕ) : Bits k × Register p n ≃ Register p (n+k) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)).trans ((Equiv.refl _).prodCongr concat)

private def join (p : Profile) (n : ℕ) :
    Extra n × Register p n ≃ Register p (n+1+(n+3)) :=
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (joinBits p n 1))).trans
    (joinBits p (n+1) (n+3))

private def relabel (p : Profile) (n : ℕ) :
    State (Extra n × Register p n) ≃ₗᵢ[ℂ] State (Register p (n+1+(n+3))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (join p n)

def larger (U : Unitary (Register p n)) : Unitary (Register p (n+1+(n+3))) :=
  (relabel p n).symm.trans ((act (fun _ : Extra n => U)).trans (relabel p n))

private theorem relabel_pack (e : Layout wt B (Register p n)) (v : State I) :
    relabel p n (inject (blankExtra n) (e.pack v)) = (extendLayout e).pack v := by
  rw [inject_pack]
  ext y
  obtain ⟨x,rfl⟩ := (join p n).surjective y
  change (taggedLayout (blankExtra n) e).pack v ((join p n).symm (join p n x)) = _
  rw [Equiv.symm_apply_apply]
  have lab (i : I) : (extendLayout e).label i =
      join p n ((taggedLayout (blankExtra n) e).label i) := rfl
  simp [Layout.pack,lab]

theorem point_single {A : Type} [DecidableEq A] (x : A) :
    point x = EuclideanSpace.single x 1 := by
  unfold point
  congr 1
  exact Subsingleton.elim _ _

theorem larger_start (e : Layout wt B (Register p n)) (U : Unitary (Register p n))
    (x : Register p n) (v : State I) (ok : prepared U x = e.pack v) :
    prepared (larger U) (extend x) = (extendLayout e).pack v := by
  have eq : point (extend x) = relabel p n (point (blankExtra n,x)) := by
    rw [point_single,point_single,relabel,EuclideanSpace.piLpCongrLeft_single]
    rfl
  change larger U (point (extend x)) = _
  rw [eq,larger,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.trans_apply,←inject_single,act_inject]
  change relabel p n (inject (blankExtra n) (prepared U x)) = _
  rw [ok,relabel_pack]

theorem larger_gate {e : Layout wt B (Register p n)} {V : Unitary I}
    {U : Unitary (Register p n)} (ok : BasisGate e V U) :
    BasisGate (extendLayout e) V (larger U) :=
  fun i hi => larger_start e U (e.label i) (V (EuclideanSpace.single i 1)) (ok i hi)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
