import Selector.Actual
import Selector.Single

/-!
# The measured public output suffices for the seeded Frodo game

The fixed-table failure score is derived from decryption with the
Frodo encoder and decoder. Only the public output law has to be
matched to an implementation of the measured selector.
-/
namespace GHS25.Selector.SeedPrefix

open scoped Classical
open Frodo.Security Frodo.Algebraic PKE GHSFrodo
open Shift.Frodo (Block encBlock decBlock singleWorst_eq failure)
noncomputable section

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 500000
set_option maxRecDepth 5500

variable {Ω I R H W S K Z : Type} [Fintype Ω] [Fintype I] [Nonempty I]
    [Fintype R] [Nonempty R] [Fintype H] [Fintype W] [Nonempty W]
    [Fintype S] [Nonempty S] [Fintype K] [Nonempty K] [Fintype Z]
    {qXOF d n bits u c : ℕ} {B δ₁ : ℝ}
    [LinearOrder (Design d n × Block (ZMod (2^bits)) × S)]

theorem Actual.frodo (M : Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (sample : W → Residue d) (hbd : bits ≤ d)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) (Block (ZMod (2^bits)))
      R (Body d n) S K Z)
    (z : R) (g : ℕ) (hf : M.failure = failure sample bits)
    (out : ∀ (T : Table W I R n) (k : Fin u → I) (i : Fin u),
      Seed.E M.μ (fun w => choose M w (fun j => T (.inl (k j)))
        (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
      publicOutput sample (encBlock d bits) A z g T k i) :
    Actual M sample (encBlock d bits) (decBlock d bits) A z g where
  output_eq := out
  failure_eq T a v := by
    rw [hf]
    exact singleWorst_eq sample hbd T a v

end
end GHS25.Selector.SeedPrefix
