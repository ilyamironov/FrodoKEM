import SignedCPA
import Storage
import QuantumTime

/-!
Price the sampler of the signed tester and the actual compiled controller.
The construction samples the two left-or-right tapes only once. The
iteration count in run is the same one used by output in QuantumTime.
-/
namespace Frodo.Security.QuantumPuncture.Rewind.Meter
open Public Storage
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

/-- Concrete type of the independent simulator coins, including the two
functions and the two message-sized tapes. -/
abbrev Aux (J D M S C : Type) :=
  (D × M × S → M) × (C × S × M → M) × (J → M) × (J → M)

variable {J D M S R C Z H : Type} [Fintype J] [Fintype D] [Fintype M]
  [Fintype S] [Fintype R] [Fintype C] [Fintype Z]
  {msg : H → J → M} {t h : ℕ}

/-- One charge for the setup and slot banks. The digest, prekey and
final-hash banks are over all addresses in the literal sampler. -/
def setup (J PK D M S C : Type) [Fintype J] [Fintype PK] [Fintype D] [Fintype M]
    [Fintype S] [Fintype C] (u : ℕ) (p : Front) (mode : Mode) : ℕ :=
  p.total u (Fintype.card J) (Fintype.card PK) (Fintype.card (D × M × S))
    (Fintype.card (C × S × M)) mode

abbrev Controller (J D M S R C Z H : Type) [Fintype J] [Fintype D] [Fintype M]
    [Fintype S] [Fintype R] [Fintype Z] (msg : H → J → M) (t h : ℕ) :=
  ∀ s : J → S, Aux J D M S C → (J → C) →
    Control.Compiled (Dense D M S R Z h) J M H msg t
      (2 * occupancy (fun _ : J => ()) s)

/-- Banked layout. The last parameter covers the maximum temporary
and persistent storage outside the four banks, including output. -/
def peak (X T U J PK D M S C I : Type)
    [Fintype X] [Fintype T] [Fintype U] [Fintype J] [Fintype PK]
    [Fintype D] [Fintype M] [Fintype S] [Fintype C] [Fintype I]
    (t : ℕ) (mode : Mode) (extra : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card X * Fintype.card T * Fintype.card PK ^ Fintype.card U *
    Fintype.card C ^ Fintype.card J) + bits (Tapes U J PK D M S C) +
    Nat.clog 2 (draws mode) + Nat.clog 2 ((2*t+2) * Fintype.card I) + extra

variable (a : Controller J D M S R C Z H msg t h)
  (X T U PK : Type) [Fintype X] [Fintype T] [Fintype U] [Fintype PK]
  (p : Front) (r : Rates) (extra : ℕ)

def timed (U PK : Type) [Fintype U] [Fintype PK] (p : Front) (r : Rates) :
    Signed.Test J M S (Aux J D M S C) C :=
  fun s w body m mode =>
    output (setup J PK D M S C (Fintype.card U) p mode) r (a s w body).plan m mode

/-- The test being priced is an argument to the predicate. The price
is derived on every draw, including salt collisions and unused slots. -/
def Accounted (test : Signed.Test J M S (Aux J D M S C) C) : Prop :=
  timed a U PK p r = test ∧
    ∀ (s : J → S) (w : Aux J D M S C) (body : J → C) (m : J → M)
      (mode : Mode) (j : Fin (draws mode)),
    let c := a s w body
    let f := setup J PK D M S C (Fintype.card U) p mode
    (run f r c.plan m j.val).2 ≤ limit f r t (2 * Fintype.card J) mode ∧
    liveBits X T U J PK D M S C (Dense D M S R Z h) c m (draws mode) extra =
      peak X T U J PK D M S C (Dense D M S R Z h) t mode extra ∧
    ∀ inputs : List (Dense D M S R Z h),
      (List.zipWith (fun v i => (v.probe.candidates i).card)
        ((Work.trace j.val).flatMap (Work.positions c.plan)) inputs).sum ≤
          (2 * draws mode - 1) * 2 * (t * (2 * occupancy (fun _ : J => ()) s))

theorem signed_accounted [Nonempty M] [Nonempty S] :
    Accounted a X T U PK p r extra (Signed.testOf a) := by
  constructor
  · funext s w body m mode
    exact erase _ _ _ _ _
  intro s w body m mode j
  refine ⟨(time_le _ _ (a s w body) mode j).trans (limit_mono (width_le s) _ _ _ _),
    ?_, comparisons_le (a s w body) mode j⟩
  exact live_bits X T U J PK D M S C _ (a s w body) m _ _

/-- The space bound carries over to any caller's budget on the compiled height
when the public, private and temporary banks are fixed. -/
theorem peak_height {b : ℕ} (hb : h ≤ b) (mode : Mode) (t : ℕ) :
    peak X T U J PK D M S C (Dense D M S R Z h) t mode extra ≤
      peak X T U J PK D M S C (Dense D M S R Z b) t mode extra := by
  unfold peak Storage.Dense
  rw [space_card, space_card]
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.clog_mono_right 2 ?_) _) _
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by
    simp only [Fintype.card_sum, Fintype.card_option]
    omega) hb

end
end Frodo.Security.QuantumPuncture.Rewind.Meter
