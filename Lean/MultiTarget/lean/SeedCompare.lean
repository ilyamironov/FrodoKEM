import SeedPresample
import SeedLift

/-! Average both branches over full independent tapes. The challenge schedule may
depend on all earlier observations. The final cost counts the public seed read
budget plus all slots, with no injectivity restriction on the challenge tapes. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open QuantumChallengeCell (emptyInit emptyInit_unit frame sampleFrame)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

open Finset
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

variable (T : Tables u D M S C M) (pk : Fin u → D) (enc : D → M → R → C)

variable (dummy : GHS5.Slot u c → M) (b : Bool) (z : R) [Nonempty S]
open Figure5MixtureSecurity Frodo SHAKEMatrix
open Rewind
open private Rewind.Public.uniform_product from SecurityProofs.Quantum.RewindIND

theorem live_mean (inj : Function.Injective pk)
    (a : Code u c D M S R C M Z) (ψ : State Z) {g h d : ℕ} (cap : Bounded a Finset.univ g h d) :
    (mean (flat (GHS5.Slot u c → M)) fun m => mean (flat (GHS5.Slot u c → S)) fun salt =>
      simulator T pk salt m dummy b enc z a ψ) =
      roll T pk enc dummy b z false a [] (emptyInit ψ) := by
  let f := fun (m : GHS5.Slot u c → M) (s : GHS5.Slot u c → S) =>
    simulator T pk s m dummy b enc z a ψ
  erw [Rewind.Public.uniform_product f, Rewind.Public.uniform_mean]
  simp only [f, simulator_play T pk _ _ enc dummy b z inj]
  exact play_average T pk enc dummy b z false a cap [] (emptyInit ψ)

theorem swap_mean (a : Code u c D M S R C M Z) (ψ : State Z)
    {g h d : ℕ} (cap : Bounded a Finset.univ g h d) :
    (mean (flat (GHS5.Slot u c → M)) fun m => mean (flat (GHS5.Slot u c → S)) fun salt =>
       mean (flat (GHS5.Slot u c → R)) fun r =>
       swapped T pk salt m r (keysFor T pk salt m r dummy b enc) enc a [] (emptyInit ψ)) =
      roll T pk enc dummy b z true a [] (emptyInit ψ) := by
  let f := fun (m : GHS5.Slot u c → M) (s : GHS5.Slot u c → S) =>
    mean (flat (GHS5.Slot u c → R)) fun r =>
      swapped T pk s m r (keysFor T pk s m r dummy b enc) enc a [] (emptyInit ψ)
  erw [Rewind.Public.uniform_product f, Rewind.Public.uniform_mean]
  simp only [f, Rewind.Public.uniform_mean, presample T pk _ _ enc dummy b z a cap]
  exact play_average T pk enc dummy b z true a cap [] (emptyInit ψ)

/-- Fixed public keys and auxiliary functions. One branch, without conditioning
on the sampled message/salt vector or on the seed table. -/
theorem adaptive_seed (inj : Function.Injective pk)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖=1)
    {g h d : ℕ} (cap : Bounded a Finset.univ g h d) (large : 4 ≤ Fintype.card R) :
    |(mean (flat (GHS5.Slot u c → M)) fun m => mean (flat (GHS5.Slot u c → S)) fun salt =>
      simulator T pk salt m dummy b enc z a ψ) -
     (mean (flat (GHS5.Slot u c → M)) fun m => mean (flat (GHS5.Slot u c → S)) fun salt =>
       mean (flat (GHS5.Slot u c → R)) fun r =>
       swapped T pk salt m r (keysFor T pk salt m r dummy b enc) enc a [] (emptyInit ψ))| ≤
       seedCost u c M S R g := by
  rw [live_mean T pk enc dummy b z inj a ψ cap, swap_mean T pk enc dummy b z a ψ cap]
  exact roll_gap T pk enc dummy b z a ψ unit cap large

end
end Frodo.Security.SeedOnly
