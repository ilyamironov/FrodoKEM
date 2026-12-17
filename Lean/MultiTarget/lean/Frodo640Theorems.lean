import Selector.DuplicateColumn
import Selected640

/-!
Multi-target CCA from multi-target CPA for standard FrodoKEM-640.
Each bound P applies to the named test at its own cost. The CPA experiments
use a single bit and a shared expansion. The second conclusion in each
theorem can be used with either a selection bound or a column bound.
-/

namespace Frodo.Security.MultiTarget640
open Frodo Figure5Profile
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option warn.classDefReducibility false
set_option synthInstance.maxSize 4400

section ClassicalCCA
open Figure5Matching
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody
open Figure5MixtureSecurity (mean advantage game)
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)

/-- Unnormalized classical charge divided by the number of padded G₂ slots. -/
def classicalSelection (p : Profile) (base : Ietf.Primitives) (u c q : ℕ)
    (A : Setup p → Attacker p u) : ℝ :=
  let family := matrixFamily p base
  mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p)
    u c (A x) (unionRows p u c family A)) / (q : ℝ)

private theorem selected_price {W : ℝ} {q : ℕ} (hq : q = 2^64)
    (h : W / (q : ℝ) ≤ 3 / (2:ℝ)^(138.352:ℝ)) :
    (7:ℝ)/2^65 + 1/2^126 + W ≤ 1/(2:ℝ)^(62.19:ℝ) := by
  apply le_trans _ (columnLossTight_le (e := (1:ℝ)/2^32) le_rfl)
  unfold columnLossTight
  apply add_le_add le_rfl
  rw [hq, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  have a : (2:ℝ)^(138.352:ℝ) = (2:ℝ)^(74.352:ℝ)*2^(64:ℕ) := by
    rw [show (138.352:ℝ) = 74.352 + ((64:ℕ):ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  have b : (2:ℝ)^(74.352:ℝ) = (2:ℝ)^(41.352:ℝ)*2^(33:ℕ) := by
    rw [show (74.352:ℝ) = 41.352 + ((33:ℕ):ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  rw [a,b]
  generalize (2:ℝ)^(41.352:ℝ) = x
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The shared CPA experiment must satisfy the bound P for this test.
Its legality is proved by the reduction. -/
theorem classicalCCA (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (base : Ietf.Primitives)
    (u c q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : c = 2^64) (hq : q = 2^64)
    (A : Setup p → Attacker p u)
    (budget : Counted p u q b A) (hb : b ≤ 2^96 + 3*2^64)
    (hf : ∀ x pk, Within publicF (A x pk) q)
    (hd : ∀ x pk, Within decapsCost (A x pk) q)
    (ok : game (setupLaw p) p (model p (matrixFamily p base)) u c A none = 0)
    (P : ℝ)
    (cpa : let family := matrixFamily p base
           let law := sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u c
             (selectorTest p u c family A)
           ∀ legal : law none = 0, advantage law legal ≤ P) :
    let C := advantage (game (setupLaw p) p (model p (matrixFamily p base)) u c A) ok
    let g := selectorGap640 p level variant u c q b hu base A budget
    C < P + min (1/2^49) (columnLossTight g) ∧
    ((classicalSelection p base u c q A ≤ 3/(2:ℝ)^(138.352:ℝ) ∨ g ≤ 1/2^32) →
      C < P + 1/(2:ℝ)^(62.19:ℝ)) := by
  dsimp only at cpa ⊢
  let family := matrixFamily p base
  have red := cca_column640_tight p level variant u c q b hu hc hq base A budget hf hd ok hb
  have alt := cca_ideal640_weighted_tight p level variant u c q hu hc hq family A
    (unionRows p u c family A) (@unionRows_cover p u c family A) budget.within hf hd ok
  unfold classicalSelection
  dsimp only at alt red ⊢
  generalize mean (setupLaw p) (fun x => weighted (pke p (model p family x)) (wire p)
    u c (A x) (unionRows p u c family A)) = W at alt ⊢
  generalize mean (setupLaw p) (fun x => Figure5Matching.residual
    (pke p (model p family x)) (wire p) u c (A x)) = X at alt red
  generalize advantage (game (setupLaw p) p (model p family) u c A) ok = C at alt red ⊢
  unfold selectorTest at red cpa
  generalize sharedCPA (setupLaw p) (fun x => pke p (model p family x)) u c
    (profileTest p u c family A (unionRows p u c family A)) = law at cpa alt red
  generalize selectorGap640 p level variant u c q b hu base A budget = g at red ⊢
  obtain ⟨legal,h⟩ := red
  have H : C < P + min (1/2^49) (columnLossTight g) :=
    (max_lt_iff.mp h).2.trans_le (add_le_add (cpa legal) le_rfl)
  refine ⟨H, ?_⟩
  rintro (sel | gap)
  · obtain ⟨lawful,w⟩ := alt
    rw [add_assoc] at w
    exact (max_lt_iff.mp w).2.trans_le (add_le_add (cpa lawful) (selected_price hq sel))
  · exact H.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (columnLossTight_le gap)))
end ClassicalCCA

section QuantumCCA
open SeedOnly.Wire Figure5MeasuredMulti Figure5QuantumCPA
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- One bit and the same ciphertext slots for each of the two tests.
The two advantage ceilings can reflect different computational budgets. -/
theorem quantumCCA {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] [Fintype (Setup p u)]
    (level : p.level = .l640) (variant : p.variant = .standard)
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ pk, Parallel.Fits (A.play pk) D Q d)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32)
    (P₁ P_L : ℝ)
    (once : pkeAdv base c (tester base A c D Q d fit) .once ≤ P₁)
    (amp : pkeAdv base c (tester base A c D Q d fit) (.amplified 185364 (by decide)) ≤ P_L) :
    let C := Parallel.ScoreCarry.measuredAdv base A c
    let s := induced base A c D Q d fit
    C ≤ min (2^35 * P₁ + (2:ℝ)^(-(35.53:ℝ))) (4 * P_L + (2:ℝ)^(-(35.53:ℝ))) ∧
    ((selFail base s ≤ (2:ℝ)^(-(134:ℝ)) ∨ columnGap640 s base level variant hu ≤ 1/2^29) →
      C ≤ min (2^35 * P₁ + (2:ℝ)^(-(54.99:ℝ))) (4 * P_L + (2:ℝ)^(-(52.58:ℝ)))) := by
  intro C s
  have h₁ := mul_le_mul_of_nonneg_left once (by positivity : (0:ℝ) ≤ 2^35)
  have hL := mul_le_mul_of_nonneg_left amp (by norm_num : (0:ℝ) ≤ 4)
  constructor
  · exact (table4_640 level variant base A c D Q d fit hu hc hQ hd).trans
      (min_le_min (add_le_add h₁ le_rfl) (add_le_add hL le_rfl))
  · intro premise
    have h := premise.elim id (selFail_strong s base level variant hu)
    exact (selected_640 level variant base A c D Q d fit hu hc hQ hd h).trans
      (min_le_min (add_le_add h₁ le_rfl) (add_le_add hL le_rfl))
end QuantumCCA
end
end Frodo.Security.MultiTarget640

#print axioms Frodo.Security.MultiTarget640.classicalCCA
#print axioms Frodo.Security.MultiTarget640.quantumCCA
