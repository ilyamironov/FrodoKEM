import SelTransferTable
import Selector.FigurePrice
import WireUnion

/-! Identify the source-law average exactly with the selection score on the
raw, padded table. The padding never enters the output or the failure test. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5Matching Figure5MeasuredMulti
open Frodo.KEM (Profile)
open ExtractableFrodoFailure SHAKEMatrix
open private GHSFrodo.ClassicalFresh.split_vector from Selector.ClassicalFresh
open private QuantumFrodoFailure.mark from SecurityProofs.Quantum.FrodoFailure
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4800
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def fit640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u : ℕ) (hu : u = 2^32) : Fin u ↪ Seed p :=
  Classical.choice (Figure5Matching.fit640 p level variant u hu)

open DeferredSampling
variable {p : Profile} {u : ℕ} (base : Ietf.Primitives) (c : ℕ) (w : Weight p u)

private theorem rate_eq (T : RawTable p) (k : Seed p) :
    rate p (unpack p T) k = mean (fun r : Seed p => bufferBad p (T (.inl k)) (T (.inr r))) := by
  rw [rate,Rewind.Public.uniform_mean]
  refine (mean_prod (fun y : Answer p => if QuantumFrodoFailure.mark p (unpack p T) k y.1 then
    (1:ℝ) else 0)).trans ?_
  apply congrArg mean
  funext x
  dsimp only
  refine (mean_const (X:=Field p) (if QuantumFrodoFailure.mark p (unpack p T) k x then (1:ℝ) else 0)).trans ?_
  apply if_congr _ rfl rfl
  exact decide_eq_true_iff

private theorem uniform_eq {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    Figure5MixtureSecurity.mean (flat X) f = mean f := Rewind.Public.uniform_mean f

private theorem mean_dot {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) (a : Y → ℝ) :
    mean (fun x => ∑ i, f x i * a i) = ∑ i, (mean fun x => f x i) * a i := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, div_mul_eq_mul_div]

variable [Fintype (Setup p u)]

theorem sel_score_eq :
    Figure5MixtureSecurity.mean (law p u) (fun θ => ∑ i,
      w θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
        rate p θ.2.1 (θ.1 i).1) =
    tableScore (displayed p base) (bufferBad p) (selPublic w) := by
  rw [mean_law, uniform_eq]
  simp only [unpack_mean, uniform_eq]
  rw [mean_comm]
  refine equal_means _ _ ?_
  intro T
  rw [GHSFrodo.ClassicalFresh.split_vector (X:=Seed p) (Y:=Ietf.Bytes 16 × Field p)]
  refine equal_means _ _ ?_
  intro k
  rw [GHSFrodo.ClassicalFresh.split_vector (X:=Ietf.Bytes 16) (Y:=Field p)]
  refine equal_means _ _ ?_
  intro z
  have pk (fb : Fin u → Field p) (g : G₁ p) :
      (cfg base c ((fun j => (k j,z j,fb j)),unpack p T,g)).pubs =
        (fun j => displayed p base (z j) (T (.inl (k j)))) :=
    funext fun j => raw_key p base T (z j) (k j)
  simp only [pk,rate_eq,mean_dot,selPublic]

end
end Frodo.Security.SeedOnly.Wire
