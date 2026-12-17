import SignedMean

/-! A single public left/right CPA adversary. At each public setup its
    workspace may have a different dimension. Its input to the tester
    consists of public data, its own salt, auxiliary and candidate tapes,
    and the vector of challenge ciphertexts. The PKE challenger samples
    one independent seed for every ciphertext. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Signed
open Frodo Figure5MixtureSecurity SHAKEMatrix
open private Figure5QuantumCPA.atom_bind from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

abbrev Test (J M S W C : Type) :=
  (J → S) → W → (J → C) → (J → M) → Public.Mode → PMF Bool

variable {I J M H S R W C PK Θ : Type} [Fintype I] [Fintype J] [Fintype M] [Nonempty M]
    [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] [Fintype W] [Nonempty W]
    {msg : H → J → M} {q : ℕ}
    (c : ∀ (s : J → S) (_ : W) (_ : J → C),
      Control.Compiled I J M H msg q (2 * occupancy (fun _ : J => ()) s))
    (ct : (J → M) → (J → R) → J → C)

def testOf : Test J M S W C :=
  fun s w body => Public.readout (c s w body).plan

def branch (test : Test J M S W C) (mode : Public.Mode) (b : Bool) : PMF Bool :=
  (flat (J → M)).bind fun other => (flat (J → M)).bind fun m =>
    (flat (J → R)).bind fun r => (flat (J → S)).bind fun s => (flat W).bind fun w =>
      test s w (ct (if b then m else other) r) m mode

private theorem mean_sub {T : Type} [Fintype T] (μ : PMF T) (f g : T → ℝ) :
    mean μ (fun t => f t - g t) = mean μ f - mean μ g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem avgTest_eq (mode : Public.Mode) :
    avgTest c ct mode =
      Hybrid.win (branch ct (testOf c) mode true) -
        Hybrid.win (branch ct (testOf c) mode false) := by
  have real : branch ct (testOf c) mode true =
      (flat (J → M)).bind fun m =>
        (flat (J → S)).bind fun s => (flat (J → R)).bind fun r => (flat W).bind fun w =>
          testOf c s w (ct m r) m mode := by
    simp only [branch,ite_true,PMF.bind_const]
    congr 1
    funext m
    exact PMF.bind_comm _ _ _
  have dummy : branch ct (testOf c) mode false =
      (flat (J → M)).bind fun m =>
        (flat (J → S)).bind fun s => (flat (J → R)).bind fun r => (flat W).bind fun w =>
          (flat (J → M)).bind fun m' => testOf c s w (ct m r) m' mode := by
    simp only [branch,Bool.false_eq_true,ite_false]
    congr 1
    funext m
    conv_rhs => rw [PMF.bind_comm (flat (J → S)) (flat (J → R))]
    rw [PMF.bind_comm (flat (J → M)) (flat (J → R))]
    congr 1
    funext r
    rw [PMF.bind_comm (flat (J → M)) (flat (J → S))]
    congr 1
    funext s
    exact PMF.bind_comm _ _ _
  rw [real,dummy]
  simp only [avgTest,signed,testOf,Hybrid.win,Figure5QuantumCPA.atom_bind,mean_sub]

variable [Fintype Θ] (μ : PMF Θ) (view : Θ → J → PK) (enc : Public.Encrypt PK M R C)
    (test : (J → PK) → Test J M S W C) (mode : Public.Mode)

def adversary : Public.Adversary J PK M C ((J → PK) × (J → M)) where
  choose pk := (flat (J → M)).bind fun other => (flat (J → M)).bind fun m =>
    PMF.pure (other,m,pk,m)
  guess st body := (flat (J → S)).bind fun s => (flat W).bind fun w =>
    test st.1 s w body st.2 mode

/-- The outer law may contain private key-generation coins and secret
    keys. Only their public image is provided to the adversary. -/
theorem branch_eq (b : Bool) :
    Public.branch (μ.map view) enc (adversary test mode) b =
      μ.bind fun θ => branch (Public.ciphertexts enc (view θ)) (test (view θ)) mode b := by
  simp only [Public.branch,PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind,
    adversary,branch]

variable [Fintype PK]

theorem cpa_eq :
    |mean μ (fun θ =>
      Hybrid.win (branch (Public.ciphertexts enc (view θ)) (test (view θ)) mode true) -
      Hybrid.win (branch (Public.ciphertexts enc (view θ)) (test (view θ)) mode false))| =
    2 * Public.advantage (μ.map view) enc (adversary test mode) := by
  rw [Public.fair_gap,branch_eq,branch_eq,mean_sub]
  simp only [Hybrid.win,Figure5QuantumCPA.atom_bind]
  ring

theorem cpa :
    mean μ (fun θ =>
      Hybrid.win (branch (Public.ciphertexts enc (view θ)) (test (view θ)) mode true) -
      Hybrid.win (branch (Public.ciphertexts enc (view θ)) (test (view θ)) mode false)) ≤
    2 * Public.advantage (μ.map view) enc (adversary test mode) :=
  (le_abs_self _).trans_eq (cpa_eq μ view enc test mode)

end
end Frodo.Security.QuantumPuncture.Rewind.Signed
