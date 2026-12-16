import Selector.ClassicalFresh
import Selector.FigureScores
import Selector.FigureRate
import Selector.FigureKeys

/-! Match the weighted term in the ciphertext game to a public procedure
on the byte tables. The table is sampled once. Neither key labels nor
encryption labels are conditioned to be distinct. -/
namespace Frodo.Security.Figure5Matching
open Frodo Figure5Profile Figure5Expansion DeferredSampling
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open GHS25.Selector.Shift.Frodo (response)
open scoped Classical GHS25.Selector.Shift.Frodo
open private GHSFrodo.ClassicalFresh.draw_vector GHSFrodo.ClassicalFresh.split_vector
  from Selector.ClassicalFresh
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

/-- A key label selects the first component of its table cell. -/
def displayed (p : Profile) (base : Primitives) (z : Bytes 16) (v : Buffers p) : Pub p :=
  published p base z (fun j => response (design p base z) (readKey p v j))

def rowVisits (p : Profile) (base : Primitives) (u cap : ℕ)
    (A : Table p → Attacker p u) (b : Finset Bits) (T : RawTable p)
    (pk : Fin u → Pub p) (i : Fin u) : ℝ :=
  visitsAt (pke p (primitives p base (unpack p T))) (wire p) u cap (A (unpack p T)) b pk i

/-- The weight at a public input is its expected number of visits divided
by the public derivation budget. Missing slots retain probability zero. -/
def slotWeight (p : Profile) (base : Primitives) (u cap q : ℕ)
    (A : Table p → Attacker p u) (b : Finset Bits) (T : RawTable p)
    (pk : Fin u → Pub p) (i : Fin u) : ℝ :=
  rowVisits p base u cap A b T pk i / q

theorem weighted_table (p : Profile) (base : Primitives) (u cap q : ℕ) (hq : 0 < q)
    (A : Table p → Attacker p u) (b : Finset Bits) :
    Figure5MixtureSecurity.mean (tableLaw p)
      (fun T => weighted (pke p (primitives p base T)) (wire p) u cap (A T) b) =
      (q:ℝ) * tableScore (displayed p base) (bufferBad p) (slotWeight p base u cap q A b) := by
  unfold slotWeight
  rw [tableScore_div _ _ (rowVisits p base u cap A b), mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
    unpack_mean]
  unfold tableScore
  refine equal_means _ _ ?_
  intro T
  let pr := primitives p base (unpack p T)
  let key := fun x : Seed p × Bytes 16 => keyFrom p pr x.1 x.2
  unfold weighted
  rw [GHSFrodo.ClassicalFresh.draw_vector (pke p pr).keygen key (one_key_mean p pr),
      GHSFrodo.ClassicalFresh.split_vector]
  refine equal_means _ _ ?_
  intro k
  refine equal_means _ _ ?_
  intro z
  have pk : (fun j => (key (k j,z j)).1) =
      (fun j => displayed p base (z j) (T (.inl (k j)))) :=
    funext fun j => raw_key p base T (z j) (k j)
  rw [pk]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (empirical_user p base T (k i) (z i))

end
end Frodo.Security.Figure5Matching
