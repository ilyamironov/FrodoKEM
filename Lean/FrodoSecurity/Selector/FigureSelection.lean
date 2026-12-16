import Selector.FigureBudget
import Selector.FigureIdentity
import Selector.FigureNoise
import Selector.FigureTransfer
import Selector.FigureJoint
import Selector.FigureCell
import Selector.FigureKeyLaw

/-! One selection rule for the whole classical interaction. For every
matrix-seed map, the same public program supplies both the actual weights
and the independent-table weights used by the seeded DLWE tests. -/
namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion DeferredSampling
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open Figure5CrossReject (publicG₂)
open GHS25.Selector.ClassicalAccess (Mix correction price)
open GHS25.Selector.Shift.Frodo (Certificate SeedRule jointSeedGap selected_joint_seeded_lwe)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

/-- One program across all expansion tables. Each expansion query reads
one tagged buffer. The second cap counts direct public G₂ calls only. -/
def Counted (p : Profile) (u q b : ℕ) (A : Setup p → Attacker p u) : Prop :=
  ∀ h pub, GHS.XBudget publicG₂ b q (fun T : RawTable p => A (h,unpack p T) pub)

theorem Counted.within {p : Profile} {u q b : ℕ} {A : Setup p → Attacker p u}
    (h : Counted p u q b A) (x : Setup p) (pub : Fin u → Pub p) :
    USimulation.Within publicG₂ (A x pub) q := by
  obtain ⟨g,T⟩ := x
  let t : RawTable p := Sum.elim (fun s => (T .key s, T .enc s)) (fun s => (T .key s,T .enc s))
  have eq : unpack p t = T := by funext a s; cases a <;> rfl
  simpa only [eq] using (h g pub).within t

abbrev PublicRule (p : Profile) (u : ℕ) := SeedRule (Fin u) (Bytes 16) p.d p.n
abbrev FrequencyData (p : Profile) (u grid : ℕ) :=
  Certificate (wordLaw p) (Fintype.card (Fin u)) p.b grid

/-- Normalized expected visits for a fixed public setup and input. -/
def weights (p : Profile) (u cap q : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (tape : Finset Bits) (h : SeedMap) :=
  slotWeight p (family h) u cap q (fun T => A (h,T)) tape

variable {p : Profile} {u cap q b grid : ℕ} {family : SeedMap → Primitives}
  {A : Setup p → Attacker p u} {tape : Finset Bits}

theorem weight_budget (cost : Counted p u q b A) (h : SeedMap) (pub : Fin u → Pub p) :
    Mix b (u*cap+q) (fun T => weights p u cap q family A tape h T pub) := by
  exact visitsAt_mix (fun T => pke p (primitives p (family h) (unpack p T))) (wire p) cap
    (fun T => A (h, unpack p T)) tape pub (fun i => encryptBuffer p (family h) (pub i))
    (fun T i => raw_enc p (family h) T (pub i)) (cost h pub)

/-- Only the correction for colliding or read key labels uses a union
bound over users. Its multiplier is the probability of these events. -/
def transferCost (p : Profile) (u cap q b : ℕ) : ℝ :=
  let I := Fintype.card (Seed p)
  correction u I I b (min I (b+(u*cap+q))) ((u:ℝ)*table4 p) (table4 p)

theorem weights_transfer (cost : Counted p u q b A) (fit : Fin u ↪ Seed p) (h : SeedMap) :
    let W := weights p u cap q family A tape h
    (∀ pk, GHS25.Selector.Seed.IsSelection (averagedVisits W pk)) ∧
      tableScore (displayed p (family h)) (bufferBad p) W ≤
        freshScore (displayed p (family h)) (bufferRate p) W + transferCost p u cap q b :=
  transfer_visits (displayed p (family h)) (weights p u cap q family A tape h)
    (bufferNoise p u) fit (weight_budget cost h)

/-- The public inputs of the fresh test contain the derived seed and
the eight response columns. No key label is given to the test. -/
def makeRule (p : Profile) (u cap q b : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (tape : Finset Bits) (cost : Counted p u q b A)
    (fit : Fin u ↪ Seed p) (h : SeedMap) : PublicRule p u where
  choose z Y := averagedVisits (weights p u cap q family A tape h)
    (fun i => published p (family h) (z i) (fun j => Y (i,j)))
  nonneg z Y := ((weights_transfer (cap:=cap) (family:=family) (tape:=tape) cost fit h).1
    (fun i => published p (family h) (z i) (fun j => Y (i,j)))).nonneg
  total z Y := ((weights_transfer (cap:=cap) (family:=family) (tape:=tape) cost fit h).1
    (fun i => published p (family h) (z i) (fun j => Y (i,j)))).total

/-- Both gap hypotheses use ordinary single-column seeded DLWE samples.
The shift is applied by the test. The absolute value is taken after the
average over the common public matrix-seed map. -/
structure ColumnBounds (p : Profile) (u : ℕ) [NeZero u] (family : SeedMap → Primitives)
    (Q : SeedMap → PublicRule p u) (F : FrequencyData p u grid) (e : ℝ) : Prop where
  plain : jointSeedGap (fun h => design p (family h)) (wordLaw p)
    (fun h => ((Q h).experiment (design p (family h)) (wordLaw p)).test) ≤ e
  shifted : ∀ j ∈ F.active, jointSeedGap (fun h => design p (family h)) (wordLaw p)
    (fun h => ((Q h).experiment (design p (family h)) (wordLaw p)).shiftedTest
      ((F.shifts j).iid (Fin (p.n+p.n)))) ≤ e

/-- Selection has a single frequency coefficient, with a separate pair
of shared-table corrections. -/
def selectionBound (p : Profile) (u cap q b : ℕ) (e a : ℝ) : ℝ :=
  (1 + 2*(u:ℝ)*e)*a + transferCost p u cap q b

/-- Transfer a bound on the fresh public selector to the shared table.
This step does not use a particular choice of decision tests. -/
theorem weighted_of_fresh (hq : 0 < q)
    (cost : Counted p u q b A) (fit : Fin u ↪ Seed p)
    (v : ℝ) (small : mean (fun h => freshScore (displayed p (family h)) (bufferRate p)
      (weights p u cap q family A tape h)) ≤ v) :
    Figure5MixtureSecurity.mean (setupLaw p) (fun x =>
      weighted (pke p (model p family x)) (wire p) u cap (A x) tape) ≤
      (q:ℝ) * (v + transferCost p u cap q b) := by
  let W := weights p u cap q family A tape
  let K := fun h => displayed p (family h)
  let score := fun h => tableScore (K h) (bufferBad p) (W h)
  let fresh := fun h => freshScore (K h) (bufferRate p) (W h)
  have step : mean score ≤ mean fresh + transferCost p u cap q b := by
    rw [← mean_add_const]
    exact mean_le _ _ fun h => (weights_transfer (cap:=cap) (family:=family)
      (tape:=tape) cost fit h).2
  have bound := step.trans (add_le_add small (le_refl _))
  rw [setup_mean]
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg q))
  have scale {X : Type} [Fintype X] (r : ℝ) (f : X → ℝ) :
      r * mean f = mean (fun x => r * f x) := by
    simp only [mean, ← Finset.mul_sum, mul_div_assoc]
  rw [scale]
  exact mean_le _ _ fun h =>
    (weighted_table p (family h) u cap q hq (fun T => A (h,T)) tape).le

theorem weighted_selection [NeZero u] (hq : 0 < q)
    (cost : Counted p u q b A) (fit : Fin u ↪ Seed p)
    (F : FrequencyData p u grid) (e : ℝ)
    (gaps : ColumnBounds p u family (makeRule p u cap q b family A tape cost fit) F e) :
    Figure5MixtureSecurity.mean (setupLaw p) (fun x =>
      weighted (pke p (model p family x)) (wire p) u cap (A x) tape) ≤
      (q:ℝ) * selectionBound p u cap q b e (F.estimate p.n).delta := by
  refine weighted_of_fresh hq cost fit ((1 + 2*(u:ℝ)*e)*(F.estimate p.n).delta) ?_
  have num : (u:ℝ) = Fintype.card (Fin u) := by simp
  rw [num]
  have ans := selected_joint_seeded_lwe (χ:=wordLaw p) (u:=u) (B:=p.b) (L:=grid)
    (n:=p.n) (D:=p.d) (e:=e) (H:=SeedMap) (Z:=Bytes 16) (V:=Buffers p)
    (makeRule p u cap q b family A tape cost fit)
    (fun h => design p (family h)) (readKey p) (bufferRate p) (read_law p)
    (rate_bound p) F gaps.plain gaps.shifted
  exact ans

end
end Frodo.Security.Figure5Matching
