import SharedReadout
import PublicSigned
import SecurityProofs.Quantum.Figure5.LimitedReversible
import SecurityProofs.Quantum.RewindReplace

/-! One finite seed for the digest, prekey and final hash. The other component
of the derivation output is handled by the extractable seed database. -/
namespace Frodo.Security.SeedOnly.PrivateCoins
open Frodo Figure5Profile Figure5QuantumCPA SHAKEMatrix QuantumLimitedTables
open Figure5LimitedEncoding QuantumLimitedBitCost QuantumPuncture.Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
open Figure5MixtureSecurity
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
set_option maxHeartbeats 450000
set_option maxRecDepth 4500
open private Figure5QuantumCPA.pk_len Figure5QuantumCPA.derive_len Figure5QuantumCPA.finish_len
  Figure5QuantumCPA.shapes from SecurityProofs.Quantum.Figure5.QuantumXOF
open private QuantumSearchOracle.mean_map from SecurityProofs.Quantum.SearchOracle
open private Figure5LimitedEncoding.pad_injective from SecurityProofs.Quantum.Figure5.LimitedEncoding

private theorem short (p : Profile) (a : Figure5QuantumCPA.Addr p) : (serialized p a).length < bits p := by
  have h := Figure5QuantumCPA.shapes p
  unfold bits extra
  rcases a with pk | x | y
  · rw [Figure5QuantumCPA.pk_len]; omega
  · rw [Figure5QuantumCPA.derive_len]; omega
  · rw [Figure5QuantumCPA.finish_len]; omega

/-- The derivation address fits in the existing public hash field. -/
def embed (p : Profile) : Figure5QuantumCPA.Addr p ↪ Elem p where
  toFun a := (basis p).equivFun.symm fun i => bit (pad (serialized p a) i)
  inj' := by
    intro a b h
    apply serialized_injective p
    apply Figure5LimitedEncoding.pad_injective (bits p) (short p a) (short p b)
    intro i
    exact bit.injective (congrFun ((basis p).equivFun.symm.injective h) i)

abbrev Tape (p : Profile) := Figure5QuantumCPA.Addr p → Field p
abbrev Coins (p : Profile) (q : ℕ) := Fin (2*q) → Elem p

def eval {p : Profile} {q : ℕ} (c : Coins p q) (a : Figure5QuantumCPA.Addr p) :=
  decode p (QuantumLimitedTables.read (embed p) c a)

theorem bit_eval (p : Profile) (q : ℕ) (c : Coins p q) (a : Figure5QuantumCPA.Addr p) :
    let b := basis p
    let input : Word (bits p) := fun i => bit (pad (serialized p a) i)
    decode p (b.equivFun.symm (horner b input (fun i => b.equivFun (c i)))) = eval c a := by
  intro b input
  have eq : input = b.equivFun (embed p a) := (b.equivFun.apply_symm_apply input).symm
  rw [eq, horner_correct, LinearEquiv.symm_apply_apply]
  rfl

def seedBits (q m : ℕ) := 2*q*m
/-- Two sweeps through the coefficient array, with a copy in between.
Address preparation, output wiring and local controls are priced separately. -/
def queryWork (q m : ℕ) := 2*(2*q*(6*m^3+2*m^2+3*m)) + m

theorem query_count (p : Profile) (q : ℕ) :
    2 * reversibleGates (basis p) (2*q) + bits p = queryWork q (bits p) := by
  rw [reversible_count]; rfl

private theorem base_mean (p : Profile) (q : ℕ) (score : Tape p → ℝ)
    (low : Local (Figure5QuantumCPA.Addr p) (Field p) (2*q) (fun H => (score H : ℂ))) :
    mean (flat (Coins p q)) (fun c => score (eval c)) = mean (flat (Tape p)) score := by
  rw [← QuantumSearchOracle.mean_map (flat (Coins p q)) eval score]
  have same := Degree.polynomial_marginals (embed p) (decode p) (balanced p) (2*q)
  have h := (same_score _ _ _ same _ low).symm
  simp only [Complex.ofReal_re] at h
  exact h

private theorem uniform_mean {X : Type} [Nonempty X] (a b : Fintype X) (g : X → ℝ) :
    @mean X a (@flat X a _) g = @mean X b (@flat X b _) g := by
  cases Subsingleton.elim a b
  rfl

theorem exact_mean (p : Profile) [i : Fintype (Tape p)] (q : ℕ) (score : Tape p → ℝ)
    (low : Local (Figure5QuantumCPA.Addr p) (Field p) (2*q) (fun H => (score H : ℂ))) :
    mean (flat (Coins p q)) (fun c => score (eval c)) = mean (flat (Tape p)) score :=
  (base_mean p q score low).trans (uniform_mean _ i _)

theorem instrument (p : Profile) {I : Type} [Fintype I]
    (C : Circuit (Figure5QuantumCPA.Addr p) (Field p) I) (q : ℕ) (cap : cost C q) (ρ : I → I → ℂ) :
    mean (flat (Coins p q)) (fun c => expectation C ρ (eval c)) =
      mean (flat (Tape p)) (expectation C ρ) :=
  seeded_equivalent (embed p) (decode p) (balanced p) C q cap ρ

end
end Frodo.Security.SeedOnly.PrivateCoins
