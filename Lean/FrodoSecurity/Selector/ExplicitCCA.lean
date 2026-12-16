import Selector.ExplicitCoupling
import Selector.ExplicitBridge

/-!
# Classical explicit rejection against adaptive multi-target attacks

The simulator uses the public log of G answers, with no secret or
external decapsulation calls. The second theorem feeds that attack to
the single-test reduction for the common passive game.
-/
namespace Frodo.Security.GHS.ClassicalExplicit
open Games OracleComp OracleSpec DeferredSampling UCCAAverage USimulation
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8000

variable {PK SK C M S R K : Type} {u : ℕ} [NeZero u]
  [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype S] [Fintype R] [Fintype K]
  [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq S] [DecidableEq R]
  [Nonempty PK] [Nonempty M] [Nonempty S] [Nonempty R] [Nonempty K]
  [SelectableType K] [SelectableType R]
  [∀ j, SelectableType ((STU.Oracles (PK × M) S C R K).range j)]

open private from_prefix visitExcess from Selector.ExplicitCoupling

/-- One win-bias charge for a public encryption failure, an unlogged
valid ciphertext or duplicate public keys. No charge scales with the
number of issued challenges. -/
theorem to_passive (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap g d : ℕ) (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ pk, Within UQueryExtraction.gCost (A pk) g)
    (hd : ∀ pk, Within UQueryExtraction.dCost (A pk) d)
    (legal : Legal cap A) (ε : ℝ) (pos : 0 ≤ ε) (spread : ∀ p, GHS5.Spread P p ε) :
    advantage (experiment P cap A false) (experiment_total P total cap A false legal) ≤
      advantage (runROM (indCCA (Theorem8.kem P) u cap (passive P.enc A)))
        (passive_total P total cap A legal) +
      ((g:ℝ) * selectionError P cap g A + (d:ℝ) * ε + Theorem8.keyCollision P u) := by
  apply bridge P total cap g d A hg legal ε pos
  intro ks inj b f
  let T : PK × M × S → R := fun _ => Classical.arbitrary R
  have h := from_prefix P ks b f inj pos (fun i => spread (ks i).1)
    _ d (hd (fun i => (ks i).1)) [] _ [] T (Valid.empty (cap:=cap) P ks T)
  unfold visitExcess excess at h
  simp only [fill,List.not_mem_nil,ite_false] at h
  rw [← mean_sub] at h
  exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)

/-- The final IND-CPA experiment uses one hidden bit, the same number of
users and the same per-user challenge cap. The passive proof retains
its own correctness and collision terms in this composition. -/
theorem to_indCPA (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap g h d t : ℕ) (hq : 0 < g+h+d) (dummy : M)
    (A : Theorem8.Attack u PK M S C R K)
    (hg : ∀ pk, Within UQueryExtraction.gCost (A pk) g)
    (hh : ∀ pk, Within UQueryExtraction.fCost (A pk) h)
    (hd : ∀ pk, Within UQueryExtraction.dCost (A pk) d)
    (legal : Legal cap A) (ε : ℝ) (pos : 0 ≤ ε) (spread : ∀ p, GHS5.Spread P p ε) :
    let B := Theorem8.selectorTest P cap dummy (passive P.enc A)
    let ok := Theorem8.selectorTest_legal P total cap dummy (passive P.enc A)
    2 * advantage (experiment P cap A false) (experiment_total P total cap A false legal) ≤
        2 * advantage (Lemma2.experiment P cap B) ok +
        Theorem7.saltCost u cap (g+h+d) t (Fintype.card M) (Fintype.card S) +
        ((g+h+d:ℕ):ℝ) * Theorem8.selectedError P cap (g+h+d) dummy (passive P.enc A) +
        Theorem8.keyCollision P u + ((h+d:ℕ):ℝ)/Fintype.card M +
        Theorem8.replay u cap 0 (Fintype.card M) (Fintype.card S) +
        2 * ((g:ℝ) * selectionError P cap g A + (d:ℝ) * ε + Theorem8.keyCollision P u) := by
  have hop := to_passive P total cap g d A hg hd legal ε pos spread
  have budget := passive_budget P.enc A g h d hg hh hd
  have bound := Theorem8.direct_selected P total cap (g+h+d) (h+d) 0 t hq dummy
    (passive P.enc A) (fun pk => (budget pk).1) (fun pk => (budget pk).2.1)
    (fun pk => (budget pk).2.2) (passive_total P total cap A legal)
  refine (mul_le_mul_of_nonneg_left hop (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  exact add_le_add bound le_rfl

end
end Frodo.Security.GHS.ClassicalExplicit
