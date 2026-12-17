import BadSpread
import WireInit
import SecurityProofs.Quantum.ExtractableFrodoFailure

/-! For a fixed registered key, all messages have the same seed failure rate.
The expected sum of these rates uses one tagged key draw and one tagged
encryption draw per user, even with a single expansion shared by all users. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open ExtractableFrodoFailure
open Frodo.KEM (Profile)
open private QuantumFrodoFailure.mark from SecurityProofs.Quantum.FrodoFailure
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 430000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem witness {PK SK C M R : Type} [Fintype M] [Nonempty M]
    [Fintype R] [Nonempty R] {u : ℕ} [NeZero u]
    (P : STU.Base PK SK C M R) (ks : GHS5.Keys u PK SK) :
    ∃ (i : Fin u) (m : M), GHS5.worst P ks = DeferredSampling.mean
      (fun r => if P.dec (ks i).2 (P.enc (ks i).1 m r) = some m then 0 else 1) := by
  let w := CorrectnessBudget.worstMessage (AdaptivePCO.loss P (PMF.uniformOfFintype R))
  obtain ⟨i,_,he⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (fun i => w (ks i))
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (AdaptivePCO.loss P (PMF.uniformOfFintype R) (ks i))
  refine ⟨i,m,?_⟩
  rw [GHS5.worst,GHS.setupFailure,he]
  unfold w
  rw [CorrectnessBudget.worstMessage,hm,AdaptivePCO.loss,
    ←GHS.mean_failure (fun r => P.dec (ks i).2 (P.enc (ks i).1 m r) = some m)]

private theorem rate_seed (p : Profile) (T : Figure5Expansion.Table p) (sk : Seed p) :
    rate p T sk = DeferredSampling.mean
      (fun r => if QuantumFrodoFailure.mark p T sk r then 1 else 0) := by
  rw [rate,Rewind.Public.uniform_mean]
  exact (DeferredSampling.mean_prod (fun y : Answer p =>
    if QuantumFrodoFailure.mark p T sk y.1 then 1 else 0)).trans
      (congrArg DeferredSampling.mean (funext fun r => DeferredSampling.mean_const (X := Field p) (if QuantumFrodoFailure.mark p T sk r then 1 else 0)))

variable (p : Profile) (base : Ietf.Primitives) (u c : ℕ) [NeZero u]

/-- The registered game resolves the digest of a given user to that user's
public key. For this key a failing encryption seed is determined by the
two tagged noise buffers alone. -/
theorem failure_witness (θ : Setup p u) (inj : Function.Injective (digest (cfg base c θ))) :
    ∃ i : Fin u, failure (primitives p base θ.2.1) (cfg base c θ) =
      rate p θ.2.1 (θ.1 i).1 := by
  let pr := primitives p base θ.2.1
  let conf := cfg base c θ
  let P := registered pr conf
  obtain ⟨i,m,h⟩ := witness P (listed conf)
  refine ⟨i,h.trans ?_⟩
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

variable [Fintype (Setup p u)]

theorem failure_union (ε : ℝ) :
    (mean (law p u) fun θ => if good base c ε θ then
      failure (primitives p base θ.2.1) (cfg base c θ) else 0) ≤
      u * (tableFailureMass p).toReal := by
  let total := fun θ : Setup p u => ∑ i, rate p θ.2.1 (θ.1 i).1
  apply le_trans (b := mean (law p u) total)
  · apply mean_mono
    intro θ _
    split
    next h =>
      obtain ⟨i,he⟩ := failure_witness p base u c θ h.1
      rw [he]
      exact Finset.single_le_sum (f := fun j => rate p θ.2.1 (θ.1 j).1)
        (fun j _ => rate_nonneg ..) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun _ _ => rate_nonneg ..
  · rw [mean_law]
    simp only [total,const_mean,mean_sum,mean_rate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,le_refl]

theorem failure_table4 (ε : ℝ) :
    (mean (law p u) fun θ => if good base c ε θ then
      failure (primitives p base θ.2.1) (cfg base c θ) else 0) ≤ u * table4 p :=
  (failure_union p base u c ε).trans (mul_le_mul_of_nonneg_left (tableFailureMass_lt p).le
    (Nat.cast_nonneg u))

end
end Frodo.Security.SeedOnly.Wire
