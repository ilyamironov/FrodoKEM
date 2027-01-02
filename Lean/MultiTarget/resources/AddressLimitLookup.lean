import AddressLimitAgreement

/-! A clean implementation of a full address lookup must touch every
address. A changed answer is detectable by one basis amplitude. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressLimit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins RewindAmplify Assembly
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

variable {I R : Type} [Fintype I] [Fintype R] {b : ℕ}

theorem same_point {x y : I} (he : ∀ ψ : State I, ψ x = ψ y) : x = y := by
  by_contra ne
  have h := he (EuclideanSpace.single x 1)
  simp [Ne.symm ne] at h

theorem private_inj (i₀ : I) (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b)
    (enc : Field p ↪ QROM.Word b) : Function.Injective (xorGate view enc) := by
  intro h h' eq
  funext a
  let r := (view i₀).2.2
  have point : view.symm (a,enc (h a),r) = view.symm (a,enc (h' a),r) := by
    apply same_point
    intro ψ
    have same := congrArg (fun V : Unitary I => V ψ (view.symm (a,fun _ => false,r))) eq
    simpa only [PrivateCoins.Program.xor_apply,MatrixOracle.Fetch.zero_xor] using same
  exact enc.injective (congrArg (fun x => x.2.1) (view.symm.injective point))

theorem shared_inj (i₀ : I) (view : I ≃ QROM.Basis (Shared.Address p) R b)
    (enc : Shared.Answer p ↪ QROM.Word b) {T T' : Table p}
    (eq : Shared.query view enc T = Shared.query view enc T') (a : Shared.Address p) :
    Shared.read T a = Shared.read T' a := by
  let r := (view i₀).2.2
  have point : view.symm (a,enc (Shared.read T a),r) =
      view.symm (a,enc (Shared.read T' a),r) := by
    apply same_point
    intro ψ
    have same := congrArg (fun V : Unitary I => V ψ (view.symm (a,fun _ => false,r))) eq
    simpa only [Shared.query_apply,MatrixOracle.Fetch.zero_xor] using same
  exact enc.injective (congrArg (fun x => x.2.1) (view.symm.injective point))

theorem field_alternative (p : Profile) : ∃ u v : Field p, u ≠ v := by
  have b : 0 < p.secBytes := by
    unfold Profile.secBytes Profile.b
    cases p.level <;> decide
  refine ⟨Vector.replicate _ 0, Vector.replicate _ 1, fun eq => ?_⟩
  have h := congrArg (fun x : Field p => x[0]'b) eq
  simp at h

variable (e : I → Register p w) (inj : Function.Injective e)
    (clean : ∀ i, addr (e i).1 = blank p) (i₀ : I) (gs : List (Op p w))

include inj clean i₀ in
theorem private_all (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b)
    (enc : Field p ↪ QROM.Word b)
    (ok : ∀ h T, Along e (xorGate view enc h) (Assembly.gate h T (block gs))) :
    Finset.univ ⊆ (touched gs).image Prod.snd := by
  intro a _
  by_contra miss
  obtain ⟨u,v,ne⟩ := field_alternative p
  let h : Tape p := fun _ => u
  let h' : Tape p := Function.update h a v
  let T : Table p := fun _ _ => Vector.replicate _ 0
  have eq : Agree (touched gs) h h' T T := by
    intro x hx
    have ha : x.2 ≠ a := fun q => miss (Finset.mem_image.mpr ⟨x,hx,q⟩)
    exact ⟨(Function.update_of_ne ha v h).symm,rfl⟩
  have same := along_agree e inj clean gs (fun h _ => xorGate view enc h) ok eq
  have res := congrFun (private_inj i₀ view enc same) a
  apply ne
  simpa only [h',Function.update_self,h] using res

include inj clean i₀ in
theorem private_swaps (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b)
    (enc : Field p ↪ QROM.Word b)
    (ok : ∀ h T, Along e (xorGate view enc h) (Assembly.gate h T (block gs))) :
    Fintype.card (Figure5QuantumCPA.Addr p) ≤ 1 + swaps gs := by
  rw [← Finset.card_univ]
  exact (Finset.card_le_card (private_all e inj clean i₀ gs view enc ok)).trans
    (Finset.card_image_le.trans (touched_size gs))


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit
