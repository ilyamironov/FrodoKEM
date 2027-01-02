import MatCarry

/-! Place a bank-controlled controller in a single register via a wire
bijection. Event membership reduces to one finite set in that register. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open QuantumPuncture QuantumPuncture.Rewind
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
open Assembly RewindAmplify QuantumChallengeCell Loader
namespace Place
variable {D I K R : Type} [Fintype D] [Fintype I] [Fintype K] [Fintype R]
    {wt : I → ℕ} {B : ℕ} (b : D × K ≃ R)

def basis : State (D × K) ≃ₗᵢ[ℂ] State R :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ b

def whereAt (d : D) (e : Layout wt B K) : Layout wt B R :=
  ⟨fun i => b (d,e.label i),
   fun i j hi hj h => e.faithful i j hi hj (congrArg Prod.snd (b.injective h))⟩

def select (U : D → Unitary K) : Unitary R :=
  ((basis b).symm.trans (act U)).trans (basis b)

def eventSet (E : D → Finset K) : Finset R :=
  Finset.univ.filter fun x => (b.symm x).2 ∈ E (b.symm x).1

theorem point_eq (x : D × K) : (basis b).symm (point (b x)) = point x := by
  ext y
  simp [basis,LinearIsometryEquiv.piLpCongrLeft_symm,point]

theorem pack_eq (d : D) (e : Layout wt B K) (v : State I) :
    basis b (inject d (e.pack v)) = (whereAt b d e).pack v := by
  rw [inject_pack]
  ext y
  simp [basis,LinearIsometryEquiv.piLpCongrLeft_apply,Layout.pack,whereAt,taggedLayout,
    b.eq_symm_apply]
  exact Finset.sum_congr rfl (fun i _ => by split <;> simp_all)

theorem gate_ok (d : D) (e : Layout wt B K) (V : Unitary I) (U : D → Unitary K)
    (ok : BasisGate e V (U d)) :
    BasisGate (whereAt b d e) V (select b U) := by
  intro i hi
  change select b U (point (b (d,e.label i))) = _
  rw [select, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    point_eq, ← inject_single, act_inject]
  exact (congrArg (fun x => basis b (inject d x)) (ok i hi)).trans (pack_eq ..)

theorem start_ok (d : D) (e : Layout wt B K) (U : D → Unitary K) (k : K) (v : State I)
    (ok : prepared (U d) k = e.pack v) :
    prepared (select b U) (b (d,k)) = (whereAt b d e).pack v := by
  change select b U (point (b (d,k))) = _
  rw [select, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    point_eq, ← inject_single, act_inject]
  exact (congrArg (fun x => basis b (inject d x)) ok).trans (pack_eq ..)

theorem test_ok (d : D) (e : Layout wt B K) (S : Finset I) (E : D → Finset K)
    (ok : BasisTest e S (LinearIsometryEquiv.refl ℂ _) (E d)) :
    BasisTest (whereAt b d e) S (LinearIsometryEquiv.refl ℂ _) (eventSet b E) := by
  intro i hi y supp
  change point (b (d,e.label i)) y ≠ 0 at supp
  have h : y = b (d,e.label i) := by
    by_contra hn
    exact supp (by simp [point,hn])
  rw [h]
  simpa [eventSet] using (ok i hi (e.label i) (by change point _ _ ≠ 0; simp [point]))

end Place
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
