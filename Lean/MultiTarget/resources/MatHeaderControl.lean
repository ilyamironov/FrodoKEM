import MatHeaderPrepare
import MatHeaderLocal

/-! Apply a controlled one-qubit rotation to the two distinguished
wires of the packed register. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I H : Type} {n : ℕ}

open QuantumPuncture

variable [Fintype H]

def control {m : ℕ} (c t : Fin m) (ne : c ≠ t) (U : Unitary Bool) : Unitary (Reg H m) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Local.separate (H:=H) t)
  (e.trans (QuantumChallengeCell.act (fun r =>
    if r.2 ⟨c,ne⟩ then U else LinearIsometryEquiv.refl ℂ _))).trans e.symm

theorem control_apply {m : ℕ} (c t : Fin m) (ne : c ≠ t) (U : Unitary Bool)
    (ψ : State (Reg H m)) (x : Reg H m) :
    control c t ne U ψ x =
      (if x.2 c then U else LinearIsometryEquiv.refl ℂ _)
        (WithLp.toLp 2 fun b => ψ (x.1,Function.update x.2 t b)) (x.2 t) := by
  rw [control,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  let V := if x.2 c then U else LinearIsometryEquiv.refl ℂ _
  change V (WithLp.toLp 2 fun b =>
    ψ ((Local.separate (H:=H) t).symm (((Local.separate (H:=H) t) x).1,b))) (x.2 t) = _
  apply congrArg (fun z : State Bool => V z (x.2 t))
  ext b
  simp only
  apply congrArg (fun y => ψ y)
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = t <;> simp [Local.separate,h]

abbrev ancilla (n : ℕ) (i : Fin 2) := work n (n+3) i

theorem ancilla_ne (n : ℕ) : ancilla n 0 ≠ ancilla n 1 := by simp [ancilla,work]

def spin (U : Unitary Bool) : Unitary (Reg H (width n)) :=
  control _ _ (ancilla_ne n) U

omit [Fintype H] in
theorem revise (x : Reg H n) (a b c : Bool) :
    ((form x a b).1,Function.update (form x a b).2 (ancilla n 1) c) = form x a c := by
  have h := packed_put x.2 (pair a b) (fun _ : Fin (n+3) => false) 1 (b ^^ c)
  rw [put_one,show (b ^^ (b ^^ c)) = c from by cases b <;> cases c <;> rfl] at h
  rw [put,work_val,show (pair a b 1 ^^ (b ^^ c)) = c from by cases b <;> cases c <;> rfl] at h
  exact Prod.ext rfl h

theorem spin_apply (U : Unitary Bool) (ψ : State (Reg H (width n))) (x : Reg H n) (a b : Bool) :
    spin U ψ (form x a b) =
      (if a then U else LinearIsometryEquiv.refl ℂ _)
        (WithLp.toLp 2 fun c => ψ (form x a c)) b := by
  have hz (i : Fin 2) : (form x a b).2 (ancilla n i) = pair a b i :=
    work_val x.2 (pair a b) (fun _ : Fin (n+3) => false) i
  rw [spin,control_apply,hz,hz]
  simp only [revise]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
