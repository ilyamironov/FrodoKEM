import MatHeaderControl
import MatHeaderQubit
import MatHeaderAlong

/-! Implement a two-level instruction by reversible local preparation,
one controlled single-qubit rotation, and the inverse preparation. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I H : Type} {n : ℕ}

open QuantumPuncture

variable [Fintype H]

def perm : List (Atom H n) → Unitary (Reg H n)
  | [] => LinearIsometryEquiv.refl ℂ _
  | a :: xs => a.lower.run.trans (perm xs)

theorem perm_apply (xs : List (Atom H n)) (ψ : State (Reg H n)) :
    perm xs ψ = eval xs ψ := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons x xs ih => exact ih (x.lower.run ψ)

variable (s : Step (Reg H n))

theorem arrange_eq (k : Pair s.i s.j) :
    arrange s.i s.j k.val = form s.i true (classify s.i s.j k).val := by
  by_cases h : k.val = s.i
  · simp [arrange,classify,h]
  · rw [arrange,ite_eq_left k.property]
    simp [classify,h]

theorem spin_correct (ψ : State (Reg H n)) (t : State (Reg H (width n)))
    (h : ∀ z, t (arrange s.i s.j z) = ψ z) (z : Reg H n) :
    spin (renamed s).gate t (arrange s.i s.j z) = s.gate ψ z := by
  by_cases hz : z = s.i ∨ z = s.j
  · let k : Pair s.i s.j := ⟨z,hz⟩
    change spin _ t (arrange _ _ k.val) = _
    rw [arrange_eq,spin_apply,ite_eq_left rfl]
    refine qubit s ψ _ ?_ k
    intro m
    change t (form s.i true (classify s.i s.j m).val) = _
    rw [←arrange_eq,h]
  · have off : arrange s.i s.j z = embed z := by rw [arrange,ite_eq_right hz]
    rw [s.outside _ _ (fun a => hz (.inl a)) (fun b => hz (.inr b)),←h,off,embed,spin_apply]
    rfl

def circuit : Unitary (Reg H (width n)) :=
  let p := perm (prep s.i s.j)
  p.trans ((spin (renamed s).gate).trans p.symm)

theorem implements : Along embed s.gate (circuit s) := by
  let p := perm (prep s.i s.j)
  have stage (v : State (Reg H (width n))) (z : Reg H n) :
      p v (arrange s.i s.j z) = v (embed z) := by
    rw [show p = perm (prep s.i s.j) from rfl,perm_apply]
    exact (prep_run s.i s.j z).pull v
  intro ψ t h z
  let v := spin (renamed s).gate (p t)
  change p.symm v (embed z) = _
  rw [←stage,p.apply_symm_apply]
  exact spin_correct s ψ (p t) (fun x => (stage t x).trans (h x)) z

theorem cost : 2 * (prep s.i s.j).length ≤ 58*n+48 := by
  have := prep_size s.i s.j
  omega

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
