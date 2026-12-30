import ControlAPI
import SecurityProofs.Quantum.RewindWork
import SecurityProofs.Figure5.ExpansionAtomTable
import Mathlib.Data.Nat.Log

/-!
# Storage for the public quantum CPA distinguisher

The reference layout retains the public inputs and sampled tapes and reuses a
single monitor register for all forward and inverse calls. The counts are for
a dense encoding of the Lean types. A sparse implementation would need its own
simulation invariant. Logical widths exclude the cost of implementing gates.
-/
namespace Frodo.Security.QuantumPuncture.Rewind.Storage

open scoped Classical
open Fintype
noncomputable section

/-- Minimal width of an injective encoding of basis labels. -/
def bits (A : Type) [Fintype A] := Nat.clog 2 (card A)

theorem encoding (A : Type) [Fintype A] (w : ℕ) :
    Nonempty (A ↪ (Fin w → Bool)) ↔ bits A ≤ w := by
  rw [Function.Embedding.nonempty_iff_card_le, card_fun, card_bool, card_fin,
    bits, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- Public setup and shared expansion table each occur once. The challenger
provides one public key per user and one ciphertext body per challenge slot. -/
abbrev Inputs (Setup T U PK J C : Type) := Setup × T × (U → PK) × (J → C)

/-- Encoding the setup, table, keys and ciphertexts separately gives an
upper bound on the width of a single packed input bank. -/
theorem inputs_bits_le (X T U PK J C : Type) [Fintype X] [Fintype T]
    [Fintype U] [Fintype PK] [Fintype J] [Fintype C] :
    bits (Inputs X T U PK J C) ≤
      bits X + bits T + card U * bits PK + card J * bits C := by
  unfold bits
  apply Nat.clog_le_of_le_pow
  simp only [Inputs, card_prod, card_fun, pow_add, pow_mul', mul_assoc]
  gcongr <;> exact Nat.le_pow_clog (by decide) _

/-- In order, the fallbacks and digest oracle of resample, the two message
vectors of Signed.adversary, the salts, and the four fields of Exchange.Coins.
The seed part of G₂ uses the quantum database, separately below. -/
abbrev Tapes (U J PK D M S C : Type) :=
  (U → M) × (PK → D) × (J → M) × (J → M) × (J → S) ×
    ((D × M × S → M) × (C × S × M → M) × (J → M) × (J → M))

section Tapes

variable (U J PK D M S C : Type)
  [Fintype U] [Fintype J] [Fintype PK] [Fintype D] [Fintype M] [Fintype S] [Fintype C]

theorem tapes_card :
    card (Tapes U J PK D M S C) =
      card M ^ card U * card D ^ card PK * (card M ^ card J) ^ 4 * card S ^ card J *
        card M ^ (card D * (card M * card S)) * card M ^ (card C * (card S * card M)) := by
  simp only [Tapes, card_prod, card_fun]
  ring

/-- Exact private bits for standard salt length and equal digest/message widths.
The optional uniform amplification index is separate. -/
theorem tapes_bits (ell : ℕ) (hd : card D = 2 ^ ell) (hm : card M = 2 ^ ell)
    (hs : card S = 2 ^ (2 * ell)) :
    bits (Tapes U J PK D M S C) =
      ell * (card U + 6 * card J + card PK +
        card D * (card M * card S) + card C * (card S * card M)) := by
  rw [bits, tapes_card]
  simp only [hd, hm, hs, ← pow_mul, ← pow_add, Nat.clog_pow 2 _ (by decide)]
  ring

open SHAKEMatrix (flat flat_equiv)

/-- A uniform string at exactly this width suffices to reproduce the draws
made by resample and Signed.adversary. The last product is Exchange.Coins. -/
theorem tapes_uniform [Nonempty D] [Nonempty M] [Nonempty S] (ell : ℕ)
    (hd : card D = 2 ^ ell) (hm : card M = 2 ^ ell) (hs : card S = 2 ^ (2 * ell)) :
    let W := (D × M × S → M) × (C × S × M → M) × (J → M) × (J → M)
    let A := Tapes U J PK D M S C
    ∃ decode : (Fin (bits A) → Bool) ≃ A,
      (flat _).map decode =
        (flat (U → M)).bind fun fb => (flat (PK → D)).bind fun g =>
        (flat (J → M)).bind fun m₀ => (flat (J → M)).bind fun m₁ =>
        (flat (J → S)).bind fun s => (flat W).map fun w => (fb, g, m₀, m₁, s, w) := by
  intro W A
  have hc : card (Fin (bits A) → Bool) = card A := by
    rw [card_fun, card_bool, card_fin]
    unfold A
    rw [bits, tapes_card]
    simp only [hd, hm, hs, ← pow_mul, ← pow_add, Nat.clog_pow 2 _ (by decide)]
  refine ⟨Fintype.equivOfCardEq hc, ?_⟩
  rw [flat_equiv]
  simp only [A, Tapes, W, flat, PMFLaws.uniform_product, PMFLaws.independent,
    PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

end Tapes

section Profile

open Frodo Ietf AdaptiveNoise Figure5Expansion Figure5Profile
open Figure5ExpansionAtom (byte_card)

/-- The two tagged expansion tables are shared across users and slots. -/
theorem expansion_bits (p : KEM.Profile) :
    bits (Table p) = 16 * (32 * p.n + 64) * 2 ^ (8 * p.seedSEBytes) := by
  rw [bits, Fintype.card_pi]
  change Nat.clog 2 (∏ d ∈ ({Domain.key, Domain.enc} : Finset _), _) = _
  simp only [Row, card_fun, byte_card,
    Finset.prod_insert (by simp : Domain.key ∉ ({Domain.enc} : Finset _)),
    Finset.prod_singleton, (slot_counts p.n).1, (slot_counts p.n).2,
    ← pow_mul, ← pow_add, Nat.clog_pow 2 _ (by decide)]
  ring

theorem pub_card (p : KEM.Profile) [Fintype (Pub p)] :
    card (Pub p) = 2 ^ (128 + 8 * p.n * p.d) := by
  let eq : Pub p ≃ (Bytes 16 × (Fin p.n → Fin 8 → Fin (2 ^ p.d))) :=
    ⟨fun k => (k.seedA, k.B), fun v => ⟨v.1, v.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [card_congr eq, card_prod, byte_card, card_fun, card_fun, card_fin, card_fin, card_fin,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

theorem body_card (p : KEM.Profile) [Fintype (Body p)] :
    card (Body p) = 2 ^ ((8 * p.n + 64) * p.d) := by
  let eq : Body p ≃ ((Fin 8 → Fin p.n → Fin (2 ^ p.d)) × (Fin 8 → Fin 8 → Fin (2 ^ p.d))) :=
    ⟨fun c => (c.B', c.C), fun v => ⟨v.1, v.2⟩, fun _ => rfl, fun _ => rfl⟩
  simp only [card_congr eq, card_prod, card_fun, card_fin, ← pow_mul, ← pow_add]
  congr 1
  ring

private theorem bits_unique {A : Type} {h₁ h₂ : Fintype A} : @bits A h₁ = @bits A h₂ := by
  rw [Subsingleton.elim h₁ h₂]

/-- The private tape for the standard profiles, with u users and c slots each.
The three powers of two count the digest, prekey and final-hash addresses. -/
theorem standard_tapes_bits (p : KEM.Profile) (std : p.variant = .standard)
    [Fintype (Pub p)] [Fintype (Body p)] (u c : ℕ) :
    let ell := 8 * p.secBytes
    bits (Tapes (Fin u) (Fin u × Fin c) (Pub p) (Field p) (Field p) (Salt p) (Body p)) =
      ell * (u + 6 * (u * c) + 2 ^ (128 + 8 * p.n * p.d) + 2 ^ (4 * ell) +
        2 ^ ((8 * p.n + 64) * p.d + 3 * ell)) := by
  have hm : card (Field p) = 2 ^ (8 * p.secBytes) := byte_card _
  have hs : card (Salt p) = 2 ^ (2 * (8 * p.secBytes)) := by
    change card (Bytes p.saltBytes) = _
    rw [byte_card]
    simp only [KEM.Profile.saltBytes, std]
    congr 1
    ring
  dsimp only
  have eq := tapes_bits (Fin u) (Fin u × Fin c) (Pub p) _ _ _ (Body p) _ hm hm hs
  refine bits_unique.trans (eq.trans ?_)
  simp only [card_prod, card_fin, pub_card, body_card, hm, hs, ← pow_add]
  generalize 8 * p.secBytes = ell
  rw [show ell + (ell + 2 * ell) = 4 * ell by omega, show 2 * ell + ell = 3 * ell by omega]

end Profile

section Monitor

variable {I J M H : Type} [Fintype I] {msg : H → J → M} {t k : ℕ}

/-- The decision layer occupies a flag position even though it has no marks.
A final unused position stands for no hit so far. -/
theorem register_card (ctl : Control.Compiled I J M H msg t k) (m : J → M) :
    card (Public.Work.Register ctl.plan m) = (2 * t + 2) * card I := by
  change card (Option (Fin (ctl.plan.steps m).length) × I) = _
  rw [card_prod, card_option, card_fin]
  simp only [Public.Plan.steps, monitorLayers, List.length_append, List.length_cons,
    List.length_map, backward_length, ctl.length]
  congr 1
  omega

theorem space_card (A Y : Type) [Fintype A] [Fintype Y] (h : ℕ) :
    card (Control.Space A Y h) = card A * card Y ^ h := by
  induction h with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ h ih =>
    change card (Y × Control.Space A Y h) = _
    rw [card_prod, ih, pow_succ]
    ring

/-- The precise controller basis from Transport.controller with workspace Z,
one optional seed for every derivation address, and h deferred records. -/
abbrev Dense (D M S R Z : Type) (h : ℕ) :=
  Control.Space (M × (Z × (D × M × S → Option R)))
    ((Z ⊕ Option (D × M × S)) ⊕ M) h

variable {D S R Z : Type} [Fintype D] [Fintype M] [Fintype S] [Fintype R] [Fintype Z]
  {h : ℕ}

theorem dense_register_card
    (ctl : Control.Compiled (Dense D M S R Z h) J M H msg t k) (m : J → M) :
    card (Public.Work.Register ctl.plan m) =
      (2 * t + 2) * (card M * (card Z * (card R + 1) ^ (card D * (card M * card S))) *
        (card Z + (card D * (card M * card S) + 1) + card M) ^ h) := by
  rw [register_card]
  simp only [Dense, space_card, card_prod, card_fun, card_sum, card_option]

end Monitor

section Live

variable (Setup T U J PK D M S C I : Type)
  [Fintype Setup] [Fintype T] [Fintype U] [Fintype J] [Fintype PK]
  [Fintype D] [Fintype M] [Fintype S] [Fintype C] [Fintype I]
  {H : Type} {msg : H → J → M} {t k : ℕ}

/-- Width in distinct banks. Use L = 1 for one pass. The last term covers
auxiliary storage, including scratch, loop control, program and output. -/
def liveBits (ctl : Control.Compiled I J M H msg t k) (m : J → M)
    (L auxiliary : ℕ) : ℕ :=
  bits (Inputs Setup T U PK J C) + bits (Tapes U J PK D M S C) +
  bits (Fin L) + bits (Public.Work.Register ctl.plan m) + auxiliary

theorem live_bits (ctl : Control.Compiled I J M H msg t k) (m : J → M)
    (L auxiliary : ℕ) :
    liveBits Setup T U J PK D M S C I ctl m L auxiliary =
      Nat.clog 2 (card Setup * card T * card PK ^ card U * card C ^ card J) +
      bits (Tapes U J PK D M S C) + Nat.clog 2 L +
      Nat.clog 2 ((2 * t + 2) * card I) + auxiliary := by
  unfold liveBits bits
  rw [register_card ctl m]
  simp only [Inputs, card_prod, card_fun, card_fin, mul_assoc]

end Live

end
end Frodo.Security.QuantumPuncture.Rewind.Storage
