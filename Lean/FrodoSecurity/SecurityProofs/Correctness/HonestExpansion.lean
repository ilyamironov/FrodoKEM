import SecurityProofs.Correctness.HonestKEM
import SecurityProofs.Figure5.ExpansionFailure
import SecurityProofs.Figure5.ExpansionLaw

/-! Honest FrodoKEM with one ideal table for the two tagged expansion streams.
The encryption seed depends on the generated public key. The table used to
generate that key is reused for encapsulation and decapsulation. -/
namespace Frodo.Security.HonestKEM
open Frodo Ietf AdaptiveNoise Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical ENNReal
noncomputable section

/-- After fixing the key row, the selected encryption row has a fixed
address. The tags keep the two addresses distinct even for equal seeds. -/
theorem selected_rows (p : Profile) (s : Bytes p.seedSEBytes)
    (seed : Table p → Bytes p.seedSEBytes)
    (depends : ∀ T U, T .key s = U .key s → seed T = seed U) :
    (tableLaw p).map (fun T => (T .key s, T .enc (seed T))) =
      (tableLaw p).map (fun T => (T .key s, T .enc s)) := by
  have fixed (t : Bytes p.seedSEBytes) :=
    distinct_rows p .key .enc s t (by simp) Prod.mk
  rw [fixed s]
  ext ⟨x,y⟩
  let U : Table p := fun d _ => match d with
    | .key => x
    | .enc => Vector.replicate _ 0
  rw [← fixed (seed U), PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro T
  by_cases h : T .key s = x
  · rw [depends T U h]
  · simp [Ne.symm h]

def idealTrial (p : Profile) (base : Primitives) (k : KeyCoins p) (e : EncCoins p)
    (T : Table p) : Trial p.d p.n (AlgebraicIetf.domains p) :=
  ⟨AlgebraicIetf.ops p (primitives p base T), k.s, k.seedSE, k.z, e.u, e.salt⟩

private def encSeed (p : Profile) (base : Primitives) (k : KeyCoins p) (e : EncCoins p)
    (T : Table p) : Bytes p.seedSEBytes :=
  let o := AlgebraicIetf.ops p (primitives p base T)
  let pk := (Algebraic.pkeKeygen o (o.matrixSeed k.z) k.seedSE).1
  (o.derive (o.hashPK pk) e.u e.salt).1

private theorem encSeed_depends (p : Profile) (base : Primitives) (k : KeyCoins p)
    (e : EncCoins p) (T U : Table p) (h : T .key k.seedSE = U .key k.seedSE) :
    encSeed p base k e T = encSeed p base k e U := by
  simp only [encSeed, Algebraic.pkeKeygen, keyNoise_rows, sampled_table, h]
  simp only [AlgebraicIetf.ops, master_seed, matrix, public_hash, derivation]

private theorem eventMass_eq {Ω : Type} (μ : PMF Ω) (f : Ω → Prop) :
    eventMass μ f = (μ.map (fun x => decide (f x))) true := by
  simp [eventMass, PMF.map_apply]

/-- The actual honest encryption seed gives precisely the Table 4
decoding error for every fixed choice of tapes and other primitives. -/
theorem recovered_failure_eq (p : Profile) (base : Primitives) (k : KeyCoins p) (e : EncCoins p) :
    eventMass (tableLaw p) (fun T => recovered (idealTrial p base k e T) ≠ e.u) =
      tableFailureMass p := by
  let bad := fun r : Row p .key × Row p .enc =>
    decide (noiseBad p (readSlots p .key r.1) (readSlots p .enc r.2))
  rw [eventMass_eq]
  calc
    _ = (((tableLaw p).map (fun T => (T .key k.seedSE, T .enc (encSeed p base k e T)))).map bad) true := by
      rw [PMF.map_comp]
      apply congrArg (fun f => ((tableLaw p).map f) true)
      funext T
      apply decide_eq_decide.mpr
      exact table_failure_iff p base T ((idealTrial p base k e T).ops.matrixSeed k.z)
        k.seedSE (encSeed p base k e T) e.u
    _ = _ := by
      rw [selected_rows p k.seedSE _ (encSeed_depends p base k e), PMF.map_comp]
      refine Eq.trans ?_ (bad_mass p k.seedSE k.seedSE)
      apply congrArg (fun f => ((tableLaw p).map f) true)
      funext T
      apply decide_eq_decide.mpr
      rfl

/-- Failure at the IETF byte interface, including implicit rejection. -/
def mismatch (p : Profile) (h : Primitives) (k : KeyCoins p) (e : EncCoins p) : Prop :=
  let keys := Ietf.KeyGen p h k
  let out := Ietf.Encapsulate p h keys.1 e
  Ietf.Decapsulate p h out.1 keys.2 ≠ out.2

/-- One shared ideal expansion table suffices, for each fixed input. -/
theorem honest_mismatch_le (p : Profile) (base : Primitives) (k : KeyCoins p) (e : EncCoins p) :
    eventMass (tableLaw p) (fun T => mismatch p (primitives p base T) k e) ≤
      tableFailureMass p := by
  have eq (T : Table p) :
      mismatch p (primitives p base T) k e ↔ ¬agrees (idealTrial p base k e T) := by
    simp only [mismatch, agrees, idealTrial, ← AlgebraicIetf.keygen_refines,
      ← AlgebraicIetf.encaps_refines, AlgebraicIetf.decaps_refines]
    rfl
  simp_rw [eq]
  rw [← recovered_failure_eq p base k e]
  exact kem_failure_le _ (idealTrial p base k e)

/-- The Table 4 bound for the actual sender and receiver bytes. The
key-generation and encapsulation tapes and remaining primitives may have
any joint law independent of the sampled expansion table. -/
theorem honest_mismatch_lt (p : Profile) {Ω : Type} (μ : PMF Ω)
    (base : Ω → Primitives) (k : Ω → KeyCoins p) (e : Ω → EncCoins p) :
    (eventMass (μ.bind fun x => (tableLaw p).map (Prod.mk x))
      (fun a => mismatch p (primitives p (base a.1) a.2) (k a.1) (e a.1))).toReal <
      (2:ℝ)^(-(FailureBounds.failureTenths (SamplerLaw.level p):ℝ)/10) := by
  refine lt_of_le_of_lt (ENNReal.toReal_mono ?_ ?_) (tableFailureMass_lt p)
  · let s : Bytes p.seedSEBytes := Vector.replicate _ 0
    rw [← bad_mass p s s]
    exact PMF.apply_ne_top _ _
  rw [eventMass_eq, PMF.map_bind, PMF.bind_apply]
  refine le_trans (b := ∑' x, μ x * tableFailureMass p) ?_ ?_
  · apply tsum_le_tsum
    intro x
    apply mul_le_mul_right
    rw [PMF.map_comp]
    have h := honest_mismatch_le p (base x) (k x) (e x)
    rw [eventMass_eq] at h
    exact h
  · simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]

end
end Frodo.Security.HonestKEM
