import MatHeaderPair

/-! Reindex a two-level instruction onto a Boolean target. If the two
indices coincide the state on false takes the phase and true is untouched. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse

open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I H : Type} {n : ℕ}

open QuantumPuncture

def classify (i j : I) : Pair i j ≃ Pair false (decide (j ≠ i)) where
  toFun k := ⟨decide (k.val ≠ i), by
    rcases k with ⟨k,rfl|rfl⟩ <;> simp⟩
  invFun k := ⟨if k.val then j else i, by split <;> simp⟩
  left_inv k := by
    apply Subtype.ext
    rcases k.property with q|q
    · simp [q]
    · by_cases h : j = i <;> simp [q,h]
  right_inv k := by
    apply Subtype.ext
    have h := k.property
    rcases h with h|h
    · simp [h]
    · by_cases e : j = i <;> simp [h,e]

variable [Fintype I]

variable {J : Type} [Fintype J]
def mapStep (s : Step I) (i j : J) (r : Pair s.i s.j ≃ Pair i j) : Step J :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ r
  ⟨i,j,(e.symm.trans s.u).trans e⟩

theorem mapStep_ok (s : Step I) (i j : J) (r : Pair s.i s.j ≃ Pair i j)
    (ψ : State I) (v : State J)
    (h : ∀ k : Pair s.i s.j, v (r k).val = ψ k.val)
    (k : Pair s.i s.j) : (mapStep s i j r).gate v (r k).val = s.gate ψ k.val := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ r
  have a : cut i j v = e (cut s.i s.j ψ) := by
    ext t
    obtain ⟨l,rfl⟩ := r.surjective t
    change v (r l).val = ψ (r.symm (r l)).val
    rw [Equiv.symm_apply_apply,h]
  let d := mapStep s i j r
  change cut d.i d.j (d.gate v) (r k) = cut s.i s.j (s.gate ψ) k
  have a' : cut d.i d.j v = e (cut s.i s.j ψ) := a
  rw [Step.inside,Step.inside,a']
  change e (s.u (e.symm (e (cut s.i s.j ψ)))) (r k) = _
  rw [e.symm_apply_apply]
  change s.u _ (r.symm (r k)) = _
  rw [Equiv.symm_apply_apply]

def renamed (s : Step I) : Step Bool := mapStep s false (decide (s.j ≠ s.i)) (classify s.i s.j)

theorem qubit (s : Step I) (ψ : State I) (v : State Bool)
    (h : ∀ k : Pair s.i s.j, v (classify s.i s.j k).val = ψ k.val)
    (k : Pair s.i s.j) : (renamed s).gate v (classify s.i s.j k).val = s.gate ψ k.val :=
  mapStep_ok s _ _ (classify s.i s.j) ψ v h k

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
