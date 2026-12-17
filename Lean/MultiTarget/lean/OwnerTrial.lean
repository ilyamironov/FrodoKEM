import OwnerRate
import Weighted
import TrialMean

/-! Measurement of a public derivation query at fixed simulator coins.
The public selector has no access to any private matrix or noise seed.
The shared table is used only through the encryption tag. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c Q : ℕ) (b : Bool)
    (T : Figure5Expansion.Table p) (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p)
local notation "J" => GHS5.Slot u c

def trialWeight (k : Derive p → Field p) (f : F p) (v m : J → Field p)
    (s : J → Salt p) (i : Fin u) : ℝ :=
  let dig := g ∘ pk
  let enc := fun x => (pke p (primitives p base T)).encrypt (pk (Function.invFun dig x))
  queryWeight ⟨k,f,fb⟩ dig s m v b enc (Classical.arbitrary _)
    (emit g (Parallel.compile (A.play pk)) (Hist.empty : History p u c)) (A.initial pk) Q i

theorem trialWeight_nonneg (k : Derive p → Field p) (f : F p) (v m : J → Field p)
    (s : J → Salt p) (i : Fin u) :
    0 ≤ trialWeight base A c Q b T pk g fb k f v m s i :=
  queryWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _

theorem trialWeight_sum (D d : ℕ) (fit : ∀ keys, Parallel.Fits (A.play keys) D Q d)
    (k : Derive p → Field p) (f : F p) (v m : J → Field p) (s : J → Salt p) :
    ∑ i, trialWeight base A c Q b T pk g fb k f v m s i ≤ 1 := by
  let witness := cfg (u:=u) base c (Classical.arbitrary _,T,g)
  unfold trialWeight
  exact queryWeight_sum _ _ _ _ _ _ _ _ _ _ (A.unit pk) Q Q d
    (parallel_bound witness (A.play pk) D Q d (fit pk))

private theorem enc_eq (T' : Figure5Expansion.Table p) (henc : T .enc = T' .enc) :
    (pke p (primitives p base T)).encrypt = (pke p (primitives p base T')).encrypt := by
  funext y msg r
  rw [← Figure5CoeffPKE.frozen_raw p base T, ← Figure5CoeffPKE.frozen_raw p base T']
  change Figure5CoeffPKE.encAt p base y msg (AdaptiveNoise.readSlots p .enc (T .enc r)) =
         Figure5CoeffPKE.encAt p base y msg (AdaptiveNoise.readSlots p .enc (T' .enc r))
  rw [henc]

theorem trialWeight_enc_eq (T' : Figure5Expansion.Table p)
    (k : Derive p → Field p) (f : F p) (v m : J → Field p)
    (s : J → Salt p) (i : Fin u) (henc : T .enc = T' .enc) :
    trialWeight base A c Q b T pk g fb k f v m s i =
      trialWeight base A c Q b T' pk g fb k f v m s i := by
  unfold trialWeight
  rw [enc_eq base T T' henc]

/-- The public selector matches the mass used in the private proof.
No conditioning on the correctness of any given key is needed. -/
theorem trialWeight_eq (θ : Setup p u) (k : Derive p → Field p) (f : F p)
    (v m : J → Field p) (s : J → Salt p) (i : Fin u) :
    trialWeight base A c Q b θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2)
      k f v m s i =
    weight (primitives p base θ.2.1) {cfg base c θ with tape := tapeIso p u c (v,m,s),f}
      k b (Classical.arbitrary _) (A.play (cfg base c θ).pubs)
      (A.initial (cfg base c θ).pubs) Q i := by
  rfl

end
end Frodo.Security.SeedOnly.Wire
