import ExchangeAvg
import SeedFacts
import SignedMean

/-! Coupling the two table exchanges to the actual post-issuance simulator.
The compared executions use the same salts, encryption coins and returned
keys. The independent pad tape provides one prekey per slot. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Exchange
open Frodo Figure5MixtureSecurity SHAKEMatrix SeedOnly GHS5
open scoped Classical
noncomputable section
set_option maxHeartbeats 80000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

abbrev Coins (J D M S C : Type) := G D M S × F C S M × (J → M) × (J → M)
abbrev Hidden (J M R : Type) := (J → M) × (J → R) × Bool

def side {J M R : Type} (b : Bool) (m : J → M) (r : J → R) : Hidden J M R := (m,r,b)

variable {D M S R C Z I : Type} {u c q : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [Nonempty S] [Fintype C] [LinearOrder (D × M × S)] [Fintype I]
local notation "J" => Slot u c
local notation "W" => Coins (Slot u c) D M S C
local notation "H" => Hidden (Slot u c) M R
attribute [local instance 2000] Classical.typeDecidableEq

variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
  (a : Code u c D M S R C M Z) (ψ : State Z)

def physical (b : Bool) :=
  mean (flat (G D M S)) fun g => mean (flat (F C S M)) fun f => mean (flat (J → M)) fun v =>
    mean (flat (J → M)) fun m => mean (flat (J → S)) fun s => mean (flat (J → R)) fun r =>
      swapped ⟨g,f,fb⟩ pk s m r (keysFor ⟨g,f,fb⟩ pk s m r v b enc) enc a []
        (QuantumChallengeCell.emptyInit ψ)

def bodyAt (m : J → M) (r : J → R) (j : J) := enc (pk j.1) (m j) (r j)

def fixed : Family J M S R (Pay J D M S C) :=
  fun m s r g f v => swapped ⟨g,f,fb⟩ pk s m r v enc a [] (QuantumChallengeCell.emptyInit ψ)

theorem physical_eq (b : Bool) :
    physical pk fb enc a ψ b =
      before (fun j : J => pk j.1) (bodyAt pk enc) (fixed pk fb enc a ψ) b := by
  have equal (g : G D M S) (f : F C S M) (v m : J → M) (s : J → S) (r : J → R) :
      keysFor ⟨g,f,fb⟩ pk s m r v b enc =
        (if b then f ∘ final (bodyAt pk enc m r) s (g ∘ addr (fun j : J => pk j.1) s m) else v) := by
    funext j
    cases b <;> simp [keysFor,final,addr,bodyAt,Tables.hash]
  simp only [physical,before,fixed,equal]

variable (P : ∀ (s : Slot u c → S) (_ : Coins (Slot u c) D M S C) (_ : Slot u c → C),
    Control.Compiled I (Slot u c) M (Hidden (Slot u c) M R) Prod.fst q (2 * occupancy (fun _ : Slot u c => ()) s))

def markGap : Family J M S R (Test J D M S C) :=
  fun m s r g f t v => Signed.gap (P s (g,f,t,v) (bodyAt pk enc m r)) (m,r,true) (m,r,false)

theorem markGap_eq :
    after (markGap pk enc P) =
      Signed.avgGap P (side true) (side false) (bodyAt pk enc) := by
  unfold after Signed.avgGap
  apply congrArg (mean _)
  funext m
  apply congrArg (mean _)
  funext s
  apply congrArg (mean _)
  funext r
  exact pack (markGap pk enc P m s r)

theorem compare_compiled (unit : ‖ψ‖ = 1) (pad : M → Equiv.Perm M)
    (pads : ∀ (m : J → M) (f : (J → M) → ℝ),
      (∑ t : J → M, f (fun j => pad (t j) (m j))) = ∑ k, f k)
    (matchRun : ∀ (m : J → M) (s : J → S) (r : J → R) (g : G D M S) (f : F C S M)
      (t v : J → M) (b : Bool),
      (P s (g,f,t,v) (bodyAt pk enc m r)).score (m,r,b) =
        swapped ⟨Patch.patch (addr (fun j : J => pk j.1) s m) g (keys m pad t),
            if b then Patch.patch (final (bodyAt pk enc m r) s (keys m pad t)) f v else f,fb⟩
          pk s m r v enc a [] (QuantumChallengeCell.emptyInit ψ)) :
    |physical pk fb enc a ψ true - physical pk fb enc a ψ false| ≤
      2 * (((Fintype.card J).choose 2 : ℝ) / (Fintype.card M * (Fintype.card S:ℝ))) +
      2 * Signed.avgGap P (side true) (side false) (bodyAt pk enc) := by
  rw [physical_eq,physical_eq,← markGap_eq]
  apply compare_avg _ _ pad pads
  · intro m s r g f v
    have h := swapped_prob ⟨g,f,fb⟩ pk s m r v enc a [] (QuantumChallengeCell.emptyInit ψ)
    simpa only [fixed,empty_unit ψ unit,one_pow] using h
  · intro m s r g f t v
    exact Signed.gap_nonneg _ _ _
  · intro m s r g f t v _ _
    unfold markGap Signed.gap
    rw [matchRun m s r g f t v true,matchRun m s r g f t v false]
    simp only [fixed,ite_true,Bool.false_eq_true,ite_false]
    exact (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)).symm.le

end
end Frodo.Security.QuantumPuncture.Rewind.Exchange
