import CoinGame
import PrivateProgram
import SharedGame

/-! The joint CPA game with one finite vector of private coefficients.
The builder receives public data only. The simulator never receives T or
a private truth table as a classical input. -/
namespace Frodo.Security.SeedOnly.Wire
open PrivateCoins
open GHS25.Selector.Shift (Law)
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Games Rewind
open Frodo.KEM (Profile)
open private Figure5QuantumCPA.atom_bind from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 220000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c : ℕ}
local notation "J" => GHS5.Slot u c
local notation "M" => Field p

structure PublicData (p : Profile) (u c : ℕ) where
  keys : Fin u → Pub p
  fallback : Fin u → Field p
  salt : GHS5.Slot u c → Salt p
  pads : (GHS5.Slot u c → Field p) × (GHS5.Slot u c → Field p)
  body : GHS5.Slot u c → Body p
  candidate : GHS5.Slot u c → Field p

structure OracleMonitor (p : Profile) (I : Type) [Fintype I] where
  program : Program p I
  initial : I
  hits : Finset I

variable {I : Type} [Fintype I] [NeZero u] [NeZero c] (build : PublicData p u c → OracleMonitor p I)

def OracleMonitor.atTape (B : OracleMonitor p I) := B.program.monitor B.initial B.hits

/-- Specification used only in the proof, to interpret the original coins. -/
def fullMachine (v : Shared.Input p u c) : Shared.Monitor p I :=
  (build ⟨v.keys,v.fallback,v.salt,v.aux.2.2,v.body,v.candidate⟩).atTape
    ((splitTape p).symm (v.digest,v.aux.1,v.aux.2.1))

def shortGuess (q : ℕ) : Guess p u c := fun pk fb m ct s w mode =>
  let B := build ⟨fun i => (pk (i,0)).1,fb,s,w,ct,m⟩
  (flat (Coins p (Program.total mode q))).bind fun seed =>
    (B.atTape (eval seed)).output (pk (0,0)).2 mode

theorem guess_eq (q : ℕ) (cap : ∀ z, (build z).program.calls ≤ q)
    (pk : J → Plain p) (fb : Fin u → M) (m : J → M) (ct : J → Body p)
    (s : J → Salt p) (w : (J → M) × (J → M)) (mode : Public.Mode) :
    Hybrid.win (shortGuess build q pk fb m ct s w mode) =
    Hybrid.win (fullGuess (Shared.test (fullMachine build)) pk fb m ct s w mode) := by
  let z : PublicData p u c := ⟨fun i => (pk (i,0)).1,fb,s,w,ct,m⟩
  have eq (h : Tape p) :
      conditional (Shared.test (fullMachine build)) pk fb m ct s w mode h =
        ((build z).atTape h).output (pk (0,0)).2 mode := by
    change ((build z).atTape ((splitTape p).symm (splitTape p h))).output _ _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [Hybrid.win, shortGuess, fullGuess, Figure5QuantumCPA.atom_bind, eq]
  exact (build z).program.same (build z).initial (build z).hits (pk (0,0)).2 q (cap z) mode

def shortBranch (q : ℕ) (base : Ietf.Primitives) (mode : Public.Mode) (b : Bool) :=
  Hybrid.win (Public.branch (plainKeys p base u c) (plainEnc p base)
    (sampleTest (shortGuess build q) mode) b)

theorem short_eq (q : ℕ) (cap : ∀ z, (build z).program.calls ≤ q)
    (base : Ietf.Primitives) (mode : Public.Mode) (b : Bool) :
    shortBranch build q base mode b = Shared.branch (fullMachine build) base mode b := by
  unfold shortBranch Shared.branch
  rw [← full_eq]
  exact sample_eq base mode b (fun pk fb m ct s w => guess_eq build q cap pk fb m ct s w mode)

variable {X W : Type} [Fintype X] [Fintype W] {n : ℕ} [LinearOrder (Derive p)]
    (μ : Law X) (base : X → Ietf.Primitives) (B : X → PublicData p u c → OracleMonitor p I)
    (q : ℕ) (A : X → Table p → Parallel.Strategy p W n u) (D Q d : ℕ)
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    (cap : ∀ x z, (B x z).program.calls ≤ q)
    (ok : ∀ x, Shared.Implements (fullMachine (B x)) (base x) (A x) D Q d (fit x))

def shortJoint (mode : Public.Mode) :=
  |μ.avg fun x => shortBranch (B x) q (base x) mode true -
    shortBranch (B x) q (base x) mode false|

include cap ok in
theorem shortJoint_eq : shortJoint μ base B q = publicJointCPA μ base A c D Q d fit := by
  rw [← Shared.joint_eq D Q d μ base A fit (fun x => fullMachine (B x)) ok]
  funext mode
  simp only [shortJoint, Shared.joint, fun x => short_eq (B x) q (cap x)]

include cap ok in
theorem publicCCA_short [Fintype (Setup p u)] (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (hδ : publicJointFail μ base A c D Q d fit ≤ δ) :
    publicJointAdv μ base A c ≤ publicLoss μ p base u c Q d L hL δ
      (shortJoint μ base B q) := by
  rw [shortJoint_eq μ base B q A D Q d fit cap ok]
  exact publicCCA_joint μ base A c D Q d fit large L hL size δ hδ

end
end Frodo.Security.SeedOnly.Wire
