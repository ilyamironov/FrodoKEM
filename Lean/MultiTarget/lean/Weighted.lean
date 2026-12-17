import Joint
import Selector.ForkGame

/-! The public selector for actual two-stage derivation samples a padded
pair-query slot of the decapsulation reference, then returns the registered
user at the measured digest, if present. The reference has no decryption key.
The challenge tape, fallback keys, prekey function and final hash in this
comparison are fixed and may be sampled by the selector. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Figure5MixtureSecurity SHAKEMatrix GHS25.Selector
open scoped Classical
open private GHS5.owner_bound from Selector.ForkGame
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3500

variable {D M S R C K SK Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

variable (T : Tables u D M S C K) (pk : Fin u → D)
    (P : STU.Base D SK C M R)
    (salt : Slot u c → S) (m : Slot u c → M) (dummy : Slot u c → K) (b : Bool)
    (enc : D → M → R → C) (z : R) (a : Code u c D M S R C K Z) (ψ : State Z)

/-- An unused slot, or a query to an unregistered digest, contributes no mass. -/
def queryWeight (g : ℕ) : Fin u → ℝ :=
  Search.userMass ((lower T pk a []).selectorTrace enc pk z salt (T.hash,m,dummy) b [] ∅
    (uniformTable ψ)) g (publicOwner pk)

theorem queryWeight_nonneg (g : ℕ) (i : Fin u) :
    0 ≤ queryWeight T pk salt m dummy b enc z a ψ g i :=
  Search.userMass_nonneg _ _ _ _

theorem queryWeight_sum [Fintype C] [Fintype K] [Nonempty S] [Nonempty K] (unit : ‖ψ‖ = 1) (g f d : ℕ)
    (cap : Bounded a Finset.univ g f d) :
    ∑ i, queryWeight T pk salt m dummy b enc z a ψ g i ≤ 1 := by
  by_cases hu : u = 0
  · subst u
    simp
  let P : STU.Base D Unit C M R := ⟨pure (pk ⟨0,Nat.pos_of_ne_zero hu⟩,()), enc, fun _ _ => none⟩
  let sk := fun _ : Fin u => ()
  let bound (t : Finset R) : (t.card : ℝ) / Fintype.card R ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < Fintype.card R)).mpr
      (Nat.cast_le.mpr (Finset.card_le_univ t))
  let A := lower T pk a []
  let tape : Tape u c D M C S K := (T.hash,m,dummy)
  have cap' : A.Bounded Finset.univ g 0 d :=
    lower_bounded T pk a [] _ g f d cap d le_rfl
  have cert := Plan.valid P pk sk z salt tape b A g 0 d cap'
    (ε := 1) (fun _ _ _ => bound _)
  let v := uniformTable (X := D × M × S) (Y := R) ψ
  have run := Tree.selector_run (failureSet P pk sk) (fun _ => 1) 1 zero_le_one
    (fun _ => bound _) (peak salt) _ ∅ _ g d cert v v (by intro x mem; simp at mem)
  have clean := Tree.selector_clean (failureSet P pk sk)
    (A.compile P pk sk z salt tape b true []) ψ unit
  have mass := run.user_subprobability clean.2.2 (publicOwner pk)
  rw [Plan.selectorTrace_eq] at mass
  exact mass

/-- The weights multiply the conditional failure probabilities before
applying the search bound. Only the comparison needs injectivity and spread. -/
theorem decapsulation_selected [Fintype SK] [Fintype C] [Fintype K] [Nonempty S] [Nonempty K] (ks : Keys u D SK) (inj : Function.Injective (pub ks))
    (z : R) (a : Code u c D M S R C K Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (g f d : ℕ) (cap : Bounded a Finset.univ g f d)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spread : ∀ i, Spread P (pub ks i) ε) :
    |(randomSeedMean (X := D × M × S) fun G =>
       direct T (pub ks) P (sec ks) salt m dummy b (join G T.pre) a [] ψ)
      - simulator T (pub ks) salt m dummy b P.enc z a ψ| ≤
    failurePrice g d (∑ i, queryWeight T (pub ks) salt m dummy b P.enc z a ψ g i *
       singleWorst P (ks i)) ε (peak salt) + jointPrice ε g d (peak salt) := by
  let A := lower T (pub ks) a []
  have cap' : A.Bounded Finset.univ g 0 d :=
    lower_bounded T (pub ks) a [] _ g f d cap d le_rfl
  let tape : Tape u c D M C S K := (T.hash,m,dummy)
  let tree := A.compile P (pub ks) (sec ks) z salt tape b true []
  have bd := Plan.budget P (pub ks) (sec ks) z salt tape b A [] _ g 0 d cap' spread
  have va := Plan.valid P (pub ks) (sec ks) z salt tape b A g 0 d cap' spread
  have err := Tree.selector_uniform (failureSet P (pub ks) (sec ks))
    (Search.rate (publicOwner (pub ks)) (fun i => singleWorst P (ks i)))
    ε lo (GHS5.owner_bound P ks inj) (peak salt) _ g d va ψ unit
  rw [Plan.selectorTrace_eq, Search.score_owner, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at err
  have main := joint_fixed (fun x : Addr D M S => x.2.2) ε lo hi salt tree g d bd ψ unit
  have eq : tree.plain ψ = (randomSeedMean (X := D × M × S) fun G =>
      direct T (pub ks) P (sec ks) salt m dummy b (join G T.pre) a [] ψ) := by
    have eq' (G : Addr D M S → R) :
        Tree.ordinary G tree ψ =
          direct T (pub ks) P (sec ks) salt m dummy b (join G T.pre) a [] ψ := by
      unfold tree
      rw [← Plan.key_rule P (pub ks) (sec ks) inj z salt tape b A []]
      exact direct_eq T (pub ks) P (sec ks) salt m dummy b z G a [] ψ
    simp only [Tree.plain,randomSeedMean,eq']
  rw [← eq]
  unfold simulator
  rw [Plan.toCPA_eq P (pub ks) (sec ks)]
  refine main.trans (add_le_add (err.trans_eq ?_) le_rfl)
  unfold failurePrice queryWeight A tape
  rw [Real.sqrt_mul' _ lo]
  ring

end
end Frodo.Security.SeedOnly

namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open QuantumDecapInstrument.Sequence Figure5MeasuredMulti
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)] (pr : Ietf.Primitives) (cfg : Config p u c)


/-- Conditional on public inputs and the auxiliary tapes, this mass uses
    the registered encryption algorithm and no secret decryption matrix. -/
def weight (k : Derive p → Field p) (b : Bool) (z : Seed p)
    (t : Parallel.Program p W n u) (ψ : State (Parallel.Work p W n)) (Q : ℕ) (i : Fin u) :=
  queryWeight (tabs cfg k) (digest cfg) (salts cfg) (messages cfg) (randomKeys cfg)
    b (registered pr cfg).enc z (emit cfg.g (Parallel.compile t) Hist.empty) ψ Q i

theorem weight_nonneg (k : Derive p → Field p) (b : Bool) (z : Seed p)
    (t : Parallel.Program p W n u) (ψ : State (Parallel.Work p W n)) (Q : ℕ) (i : Fin u) :
    0 ≤ weight pr cfg k b z t ψ Q i :=
  queryWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ _

theorem weight_sum (k : Derive p → Field p) (b : Bool) (z : Seed p)
    (t : Parallel.Program p W n u) (ψ : State (Parallel.Work p W n)) (unit : ‖ψ‖ = 1)
    (D Q d : ℕ) (fit : Parallel.Fits t D Q d) :
    ∑ i, weight pr cfg k b z t ψ Q i ≤ 1 :=
  queryWeight_sum (tabs cfg k) (digest cfg) (salts cfg) (messages cfg) (randomKeys cfg)
    b (registered pr cfg).enc z _ ψ unit Q Q d (parallel_bound cfg t D Q d fit)

theorem branch_selected (inj : Function.Injective (digest cfg)) (k : Derive p → Field p)
    (b : Bool) (z : Seed p) (t : Parallel.Program p W n u)
    (ψ : State (Parallel.Work p W n)) (unit : ‖ψ‖ = 1)
    (Q d : ℕ) (ok : Bounded (emit cfg.g (Parallel.compile t)
      (Hist.empty : History p u c)) Finset.univ Q Q d)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered pr cfg) (digest cfg i) ε) :
    |(randomSeedMean (X := Derive p) fun G =>
      Parallel.batched pr cfg b (SeedOnly.join G k) t Hist.empty ψ) -
        runSim pr cfg k b z t ψ| ≤
    GHS5.failurePrice Q d (∑ i, weight pr cfg k b z t ψ Q i *
      GHS5.singleWorst (registered pr cfg) (listed cfg i)) ε (GHS5.peak (salts cfg)) +
      GHS5.jointPrice ε Q d (GHS5.peak (salts cfg)) := by
  have proof := decapsulation_selected (tabs cfg k) (registered pr cfg) (salts cfg) (messages cfg)
    (randomKeys cfg) b (listed cfg) inj z _ ψ unit Q Q d ok ε lo hi spr
  have he (G : Derive p → Seed p) :
      SeedOnly.direct (tabs cfg k) (GHS5.pub (listed cfg)) (registered pr cfg)
        (GHS5.sec (listed cfg)) (salts cfg) (messages cfg) (randomKeys cfg) b
        (SeedOnly.join G (tabs cfg k).pre)
        (emit cfg.g (Parallel.compile t) (Hist.empty : History p u c)) [] ψ =
      Parallel.batched pr cfg b (SeedOnly.join G k) t Hist.empty ψ :=
    (same pr cfg inj k (SeedOnly.join G k) b (Parallel.compile t) Hist.empty []
      (by intro i ct; simp [Hist.empty]) ψ).trans
      (Parallel.compile_direct pr cfg b (SeedOnly.join G k) t Hist.empty ψ)
  simp only [he] at proof
  exact proof

end
end Frodo.Security.SeedOnly.Wire
