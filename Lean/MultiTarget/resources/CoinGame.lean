import FiniteCoins
import PublicSigned

/-! Commute private draws past the challenge. The hidden bit and the
challenger's coins stay outside the test, and the same T is retained. -/
namespace Frodo.Security.SeedOnly.Wire
open PrivateCoins
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Games Rewind
open Frodo.KEM (Profile)
open private SHAKEMatrix.flat_pair from SecurityProofs.Shared.SHAKEMatrix
open private Figure5QuantumCPA.atom_bind from SecurityProofs.Quantum.Figure5.QuantumRecovery
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 540000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c : ℕ}
local notation "J" => GHS5.Slot u c
local notation "M" => Field p
local notation "V" => Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)
local notation "Pads" => ((GHS5.Slot u c → Field p) × (GHS5.Slot u c → Field p))
local notation "Test" => ((GHS5.Slot u c → Rich p) → Signed.Test
  (GHS5.Slot u c) (Field p) (Salt p) V (Body p))

def splitTape (p : Profile) : Tape p ≃ G₁ p × (Derive p → Field p) × (Final p → Field p) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))

def conditional (test : Test) (pk : J → Plain p) (fb : Fin u → M) (m : J → M)
    (ct : J → Body p) (s : J → Salt p) (w : Pads) (mode : Public.Mode) (h : Tape p) :=
  test (extra pk fb (splitTape p h).1) s ((splitTape p h).2.1,(splitTape p h).2.2,w) ct m mode

private theorem groupAux {D G F W H : Type}
    [Fintype D] [Fintype G] [Fintype F] [Fintype W] [Fintype H]
    [Nonempty D] [Nonempty G] [Nonempty F] [Nonempty W] [Nonempty H]
    (e : H ≃ D × G × F) (f : D → G × F × W → PMF Bool) :
    ((flat W).bind fun w => (flat H).bind fun h => f (e h).1 ((e h).2.1,(e h).2.2,w)) =
    ((flat D).bind fun d => (flat (G × F × W)).bind (f d)) := by
  have split (w : W) : ((flat H).bind fun h => f (e h).1 ((e h).2.1,(e h).2.2,w)) =
      ((flat (D × G × F)).bind fun x => f x.1 (x.2.1,x.2.2,w)) := by
    rw [←flat_equiv e]
    simp only [PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]
  simp_rw [split]
  rw [PMF.bind_comm (flat W) (flat (D × G × F)),←SHAKEMatrix.flat_pair D _,
    ←SHAKEMatrix.flat_pair G F,←SHAKEMatrix.flat_pair G (F × W),←SHAKEMatrix.flat_pair F W]
  simp only [PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]

private theorem group (test : Test) (pk : J → Plain p) (fb : Fin u → M) (m : J → M)
    (ct : J → Body p) (s : J → Salt p) (mode : Public.Mode) :
    ((flat Pads).bind fun w => (flat (Tape p)).bind (conditional test pk fb m ct s w mode)) =
    ((flat (G₁ p)).bind fun g => (flat V).bind fun v => test (extra pk fb g) s v ct m mode) := by
  exact groupAux (W:=Pads) (splitTape p) (fun g v => test (extra pk fb g) s v ct m mode)

abbrev Guess (p : Profile) (u c : ℕ) := (GHS5.Slot u c → Plain p) →
    (Fin u → Field p) → (GHS5.Slot u c → Field p) → (GHS5.Slot u c → Body p) →
    (GHS5.Slot u c → Salt p) → ((GHS5.Slot u c → Field p) × (GHS5.Slot u c → Field p)) → Public.Mode → PMF Bool

private def uniformList (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] := flat (X → Y)

def sampleTest (g : Guess p u c) (mode : Public.Mode) :
    Public.Adversary J (Plain p) M (Body p) ((J → Plain p) × (Fin u → M) × (J → M)) where
  choose pk := (flat (Fin u → M)).bind fun fb =>
    (uniformList J M).bind fun other => (uniformList J M).bind fun m =>
      PMF.pure (other,m,pk,fb,m)
  guess st ct := (uniformList J (Salt p)).bind fun s => (flat Pads).bind fun w =>
    g st.1 st.2.1 st.2.2 ct s w mode

def fullGuess (test : Test) : Guess p u c :=
  fun pk fb m ct s w mode => (flat (Tape p)).bind (conditional test pk fb m ct s w mode)

private theorem shift {G X Y Z : Type} (g : PMF G) (x : PMF X) (y : PMF Y) (z : PMF Z)
    (f : G → X → X → Y → Z → PMF Bool) :
    (x.bind fun i => x.bind fun j => y.bind fun k => z.bind fun l => g.bind fun h => f h i j k l) =
    (g.bind fun h => x.bind fun i => x.bind fun j => y.bind fun k => z.bind fun l => f h i j k l) := by
  rw [PMF.bind_comm g x]
  apply congrArg x.bind
  funext i
  rw [PMF.bind_comm g x]
  apply congrArg x.bind
  funext j
  rw [PMF.bind_comm g y]
  apply congrArg y.bind
  funext k
  exact PMF.bind_comm _ _ _

theorem full_eq (test : Test) (base : Ietf.Primitives) (mode : Public.Mode) (b : Bool) :
    Public.branch (plainKeys p base u c) (plainEnc p base) (sampleTest (fullGuess test) mode) b =
    Public.branch (plainKeys p base u c) (plainEnc p base) (resample (Signed.adversary test mode)) b := by
  simp only [Public.branch, sampleTest, fullGuess, resample, Signed.adversary,
    PMF.bind_bind, PMF.pure_bind, group]
  apply congrArg (plainKeys p base u c).bind
  funext pk
  apply congrArg (flat (Fin u → M)).bind
  funext fb
  exact shift (flat (G₁ p)) (uniformList J M) (uniformList J (Seed p)) (uniformList J (Salt p))
    (fun g other m r s => (flat V).bind fun v => test (extra pk fb g) s v
      (Public.ciphertexts (plainEnc p base) pk (if b then m else other) r) m mode)

theorem sample_eq {g g' : Guess p u c} (base : Ietf.Primitives) (mode : Public.Mode) (b : Bool)
    (same : ∀ pk fb m ct s w, Hybrid.win (g pk fb m ct s w mode) =
        Hybrid.win (g' pk fb m ct s w mode)) :
    Hybrid.win (Public.branch (plainKeys p base u c) (plainEnc p base) (sampleTest g mode) b) =
    Hybrid.win (Public.branch (plainKeys p base u c) (plainEnc p base) (sampleTest g' mode) b) := by
  unfold Hybrid.win at *
  simp only [Public.branch,sampleTest,PMF.bind_bind,PMF.pure_bind,Figure5QuantumCPA.atom_bind,same]

end
end Frodo.Security.SeedOnly.Wire
