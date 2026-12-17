import WireInit
import MeanPrice

/-! Apply the screened average to the Figure 5 branch loss, allowing
the registered encryption tables and keys to share setup randomness. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti
open Figure5MixtureSecurity SHAKEMatrix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance 2000] Classical.typeDecidableEq

theorem screened_price {Θ : Type} [Fintype Θ] {p : Profile} {u c : ℕ} [NeZero u]
    (μ : PMF Θ) (pr : Θ → Ietf.Primitives) (A : Θ → Config p u c)
    (Q d : ℕ) (δ ε : ℝ) (good : Θ → Prop) [DecidablePred good] (t : ℝ)
    (lo : 0 ≤ ε)
    (avg : (mean μ fun θ => if good θ then failure (pr θ) (A θ) else 0) ≤ δ)
    (nt : 0 ≤ t) :
    (mean μ fun θ => if good θ then 2 * (priceMean (pr θ) (A θ) Q d ε + t) else 1) ≤
      (mean μ fun θ => if good θ then 0 else 1) +
        2 * (GHS5.failurePrice Q d δ ε (GHS5.tau u c (Salt p)) +
          GHS5.jointPrice ε Q d (GHS5.tau u c (Salt p)) + t) := by
  exact screened_decap_enum μ (fun θ => failure (pr θ) (A θ)) Q d δ ε u c (Salt p)
    (inferInstance : Fintype (GHS5.Slot u c → Salt p)) good t
    (fun θ _ => GHS5.worst_nonneg _ _) lo avg nt

end
end Frodo.Security.SeedOnly.Wire
