import SelTransferLaw
import SelTransferMix

/-! Any public quantum selector independent of the key-generation tag given
its public input has a fresh-key comparison. The comparison uses the exact
law of the measured Figure 5 game and allows arbitrary table reuse. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Figure5Matching Figure5MeasuredMulti ExtractableFrodoFailure
open Frodo.KEM (Profile)
open GHS25.Selector.Seed (IsSelection)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4800
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

theorem sel_score_bridge {p : Profile} {u : ℕ} [Fintype (Setup p u)]
    (base : Ietf.Primitives) (c : ℕ) (fit : Fin u ↪ Seed p) (w : Weight p u)
    (val : ∀ T pk g fb, IsSelection (w T pk g fb))
    (pub : ∀ T T' pk g fb i, T .enc = T' .enc → w T pk g fb i = w T' pk g fb i) :
    Figure5MixtureSecurity.mean (law p u) (fun θ => ∑ i,
      w θ.2.1 (cfg base c θ).pubs θ.2.2 (fun j => (θ.1 j).2.2) i *
        rate p θ.2.1 (θ.1 i).1) ≤
    freshScore (displayed p base) (bufferRate p) (selPublic w) + selCorrection p u :=
  (sel_score_eq base c w).trans_le (sel_transfer w val pub base fit)

end
end Frodo.Security.SeedOnly.Wire
