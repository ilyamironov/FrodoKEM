import WireUnion

/-! Resolve the selected digest before drawing fresh honest encryption coins.
For each fixed user the error event is independent of the message. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open ExtractableFrodoFailure
open Frodo.KEM (Profile)
open private QuantumFrodoFailure.mark from SecurityProofs.Quantum.FrodoFailure
open private rate_seed from WireUnion
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 430000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem choose_message {PK SK C M R : Type} [Fintype M] [Nonempty M]
    [Fintype R] [Nonempty R] (P : STU.Base PK SK C M R) (k : PK × SK) :
    ∃ m : M, GHS5.singleWorst P k = DeferredSampling.mean
      (fun r => if P.dec k.2 (P.enc k.1 m r) = some m then 0 else 1) := by
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (AdaptivePCO.loss P (PMF.uniformOfFintype R) k)
  refine ⟨m,?_⟩
  rw [GHS5.singleWorst,CorrectnessBudget.worstMessage,hm,AdaptivePCO.loss,
    ←GHS.mean_failure (fun r => P.dec k.2 (P.enc k.1 m r) = some m)]

/-- A per-user identity for the weighted failure comparison. -/
theorem singleWorst_eq_rate (p : Profile) (base : Ietf.Primitives) (u c : ℕ) [NeZero u]
    (θ : Setup p u) (inj : Function.Injective (digest (cfg base c θ))) (i : Fin u) :
    GHS5.singleWorst (registered (primitives p base θ.2.1) (cfg base c θ))
      (listed (cfg base c θ) i) = rate p θ.2.1 (θ.1 i).1 := by
  let pr := primitives p base θ.2.1
  let conf := cfg base c θ
  let P := registered pr conf
  obtain ⟨m,h⟩ := choose_message P (listed conf i)
  refine h.trans ?_
  rw [rate_seed]
  apply congrArg DeferredSampling.mean
  funext r
  have valid :
      P.dec (listed conf i).2 (P.enc (listed conf i).1 m r) ≠ some m ↔
        QuantumFrodoFailure.mark p θ.2.1 (θ.1 i).1 r = true := by
    change some ((pke p pr).decrypt (secKey conf i) ((registered pr conf).enc (digest conf i) m r)) ≠
      some m ↔ _
    rw [registered_enc pr conf inj]
    simp only [Ne,Option.some.injEq,QuantumFrodoFailure.mark,decide_eq_true_eq]
    exact table_failure_iff p base θ.2.1
      ((AlgebraicIetf.ops p pr).matrixSeed (θ.1 i).2.1) (θ.1 i).1 r m
  by_cases ok : P.dec (listed conf i).2 (P.enc (listed conf i).1 m r) = some m
  · rw [ite_eq_left ok,ite_eq_right (fun h => valid.mpr h ok)]
  · rw [ite_eq_right ok,ite_eq_left (valid.mp ok)]

end
end Frodo.Security.SeedOnly.Wire
