import SourceSetup
import SignedGlobal
import Joint

/-! Remove the KEM's private fallbacks and public-key digest table from
    the CPA public input. Both are independently sampled by the reduction.
    The common tagged expansion remains shared by all keys and ciphertexts. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open scoped Classical
open private SHAKEMatrix.flat_pair from SecurityProofs.Shared.SHAKEMatrix
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev Rich (p : Profile) := Pub p × Figure5Expansion.Table p × G₁ p × Field p
abbrev Plain (p : Profile) := Pub p × Figure5Expansion.Table p
abbrev Material (p : Profile) := Seed p × Ietf.Bytes 16

variable {p : Profile} {u c : ℕ} (base : Ietf.Primitives)
local notation "J" => GHS5.Slot u c

def view (c : ℕ) (θ : Setup p u) (j : GHS5.Slot u c) : Rich p :=
  ((cfg base c θ).pubs j.1,θ.2.1,θ.2.2,((cfg base c θ).keys j.1).2.2)

def richEnc (p : Profile) (base : Ietf.Primitives) (v : Rich p) :=
  (pke p (primitives p base v.2.1)).encrypt v.1

def plainEnc (p : Profile) (base : Ietf.Primitives) (v : Plain p) :=
  (pke p (primitives p base v.2)).encrypt v.1

def plainKey (T : Figure5Expansion.Table p) (coins : Material p) : Plain p :=
  let ops := AlgebraicIetf.ops p (primitives p base T)
  ((Algebraic.pkeKeygen ops (ops.matrixSeed coins.2) coins.1).1,T)

/-- One public key per user, copied across all slots. All encryptions use
    the same expansion that was sampled once for the key generation. -/
def plainKeys (p : Profile) (base : Ietf.Primitives) (u c : ℕ) :
    PMF (GHS5.Slot u c → Plain p) :=
  Public.slotKeys c ((flat (Fin u → Material p)).bind fun ks =>
    (tableLaw p).map fun T i => plainKey base T (ks i))

def extra (pk : J → Plain p) (fb : Fin u → Field p) (g : G₁ p) (j : J) : Rich p :=
  ((pk j).1,(pk j).2,g,fb j.1)

private def coinIso (p : Profile) (u : ℕ) :
    ((Fin u → Material p) × (Fin u → Field p)) ≃ (Fin u → KeyCoins p) where
  toFun t i := ((t.1 i).1,(t.1 i).2,t.2 i)
  invFun ks := (fun i => ((ks i).1,(ks i).2.1),fun i => (ks i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_view (p : Profile) (base : Ietf.Primitives) (u c : ℕ) :
    (law p u).map (view base c) =
      (plainKeys p base u c).bind fun pk => (flat (Fin u → Field p)).bind fun fb =>
        (flat (G₁ p)).map (extra pk fb) := by
  rw [law,←flat_equiv (coinIso p u),←SHAKEMatrix.flat_pair]
  simp only [plainKeys,PMF.map,Function.comp_apply,Public.slotKeys,PMF.bind_bind,PMF.pure_bind]
  apply congrArg (flat (Fin u → Material p)).bind
  funext ks
  rw [PMF.bind_comm (flat (Fin u → Field p)) (tableLaw p)]
  rfl

variable {M C X : Type}

/-- Only the sampler of the public adversary changes. All subsequent
    replies use the same ordinary challenge ciphertexts. -/
def resample (A : Public.Adversary J (Rich p) M C X) :
    Public.Adversary J (Plain p) M C X where
  choose pk := (flat (Fin u → Field p)).bind fun fb => (flat (G₁ p)).bind fun g =>
    A.choose (extra pk fb g)
  guess := A.guess

variable (A : Public.Adversary (GHS5.Slot u c) (Rich p) (Field p) (Body p) X)


theorem strip_branch (b : Bool) :
    Public.branch ((law p u).map (view base c)) (richEnc p base) A b =
      Public.branch (plainKeys p base u c) (plainEnc p base) (resample A) b := by
  rw [split_view]
  simp only [Public.branch,resample,PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]
  rfl

theorem strip :
    Public.advantage ((law p u).map (view base c)) (richEnc p base) A =
      Public.advantage (plainKeys p base u c) (plainEnc p base) (resample A) := by
  simp only [Public.advantage,strip_branch]

end
end Frodo.Security.SeedOnly.Wire
