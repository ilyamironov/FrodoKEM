import AddressLimitLookup

/-! Changing one tagged row witnesses the necessity of each public address. -/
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

open Figure5Matching

def solid (p : Profile) (v : UInt8) : Buffers p :=
  (Vector.replicate _ v,Vector.replicate _ v)

theorem project_ne (a : Shared.Address p) :
    Shared.project a (solid p 0) ≠ Shared.project a (solid p 1) := by
  have hp : 0 < p.n := by
    unfold Profile.n
    cases p.level <;> decide
  intro eq
  cases a with
  | inl s =>
    have b : 0 < 2 * Fintype.card (AdaptiveNoise.slots p.n .key) := by
      rw [(AdaptiveNoise.slot_counts p.n).1]
      omega
    have h := congrArg (fun x : Row p .key => x[0]'b) (Sum.inl.inj eq)
    simp [solid] at h
  | inr s =>
    have b : 0 < 2 * Fintype.card (AdaptiveNoise.slots p.n .enc) := by
      rw [(AdaptiveNoise.slot_counts p.n).2]
      omega
    have h := congrArg (fun x : Row p .enc => x[0]'b) (Sum.inr.inj eq)
    simp [solid] at h

variable {I R : Type} [Fintype I] [Fintype R] {b : ℕ}
    (e : I → Register p w) (inj : Function.Injective e)
    (clean : ∀ i, addr (e i).1 = blank p) (i₀ : I) (gs : List (Op p w))

include inj clean i₀ in
theorem shared_all (view : I ≃ QROM.Basis (Shared.Address p) R b)
    (enc : Shared.Answer p ↪ QROM.Word b)
    (ok : ∀ h T, Along e (Shared.query view enc T) (Assembly.gate h T (block gs))) :
    Finset.univ ⊆ (touched gs).image Prod.fst := by
  intro a _
  by_contra miss
  let t : RawTable p := fun _ => solid p 0
  let t' : RawTable p := Function.update t a (solid p 1)
  let h : Tape p := fun _ => Vector.replicate _ 0
  have eq : Agree (touched gs) h h (unpack p t) (unpack p t') := by
    intro x hx
    have ha : x.1 ≠ a := fun q => miss (Finset.mem_image.mpr ⟨x,hx,q⟩)
    refine ⟨rfl,?_⟩
    rw [Shared.read_unpack,Shared.read_unpack,show t' x.1 = t x.1 from
      Function.update_of_ne ha _ _]
  have same := along_agree e inj clean gs (fun _ T => Shared.query view enc T) ok eq
  have res := shared_inj i₀ view enc same a
  apply project_ne a
  simpa only [Shared.read_unpack,t',Function.update_self,t] using res

include inj clean i₀ in
theorem shared_swaps (view : I ≃ QROM.Basis (Shared.Address p) R b)
    (enc : Shared.Answer p ↪ QROM.Word b)
    (ok : ∀ h T, Along e (Shared.query view enc T) (Assembly.gate h T (block gs))) :
    Fintype.card (Shared.Address p) ≤ 1 + swaps gs := by
  rw [← Finset.card_univ]
  exact (Finset.card_le_card (shared_all e inj clean i₀ gs view enc ok)).trans
    (Finset.card_image_le.trans (touched_size gs))


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit
