import PrepState
import SparseController

/-! Replace the public plan's choice of preparation by the supplied source
circuit followed by the compiled local operations before the first probe.
The replacement preserves the score of either public readout. -/
namespace Frodo.Security.SeedOnly.Prep
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell RewindAmplify
open QuantumDecapInstrument.Sequence GHS5
open Frodo.KEM (Profile)
open Figure5Expansion
open private Control.prepare_exists from ControlCompile
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
variable {p : Profile} {I J M Y H : Type} [Fintype I] [Fintype M] [Nonempty M] [Fintype Y]
  {msg : H → J → M} {n q k : ℕ}
attribute [local instance 2000] Classical.typeDecidableEq

def first (t : Branch.Tree I J M Y H msg) (fit : t.Fits n q k) :=
  (Control.build (Sum.inr (Classical.arbitrary M) : Y ⊕ M) (t.lower (Classical.arbitrary M)) n q k
    (t.lower_fits _ fit)).first

theorem script_input (s : Control.Script I J M H msg q k) (i : I) (ψ : State I) (unit : ‖ψ‖=1) :
    (s.toCompiled i ψ unit).plan.input = s.first ψ := by
  change s.first ((Control.prepare_exists i ψ unit).choose (EuclideanSpace.single i 1)) = _
  rw [(Control.prepare_exists i ψ unit).choose_spec]

theorem branch_input (t : Branch.Tree I J M Y H msg) (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) :
    (Branch.compile t fit ψ unit).plan.input =
      first t fit (Control.blank (Sum.inr (Classical.arbitrary M) : Y ⊕ M) (Branch.put (Classical.arbitrary M) ψ) n) := by
  unfold Branch.compile Control.compile
  exact script_input _ _ _ _

theorem replace_readout [Fintype J] (P : Public.Plan I J M) (V : Unitary I) (i : I)
    (ok : prepared V i = P.input) (m : J → M) (mode : Public.Mode) :
    Hybrid.win (Public.readout {P with U := V, initial := i} m mode) =
      Hybrid.win (Public.readout P m mode) := by
  rw [Public.readout_probability,Public.readout_probability]
  change mode.score (find (P.steps m) (prepared V i)) = _
  rw [ok]

variable {Z X R : Type} [Fintype Z] [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]

theorem bank_empty (ψ : State Z) : bankState (fun _ => none : DB X R) ψ = emptyInit ψ := by
  ext ⟨z,d⟩
  by_cases h : d = (fun _ => none : DB X R) <;> simp [bankState,emptyInit,h]

theorem branch_prepared (t : Branch.Tree (Z × DB X R) J M Y H msg) (fit : t.Fits n q k)
    (ψ : State Z) (unit : ‖emptyInit (X:=X) (Y:=R) ψ‖ = 1)
    (src : Shared.Circuit p Z) (T : Table p) (z : Z) (init : prepared (src.run T) z = ψ) :
    let G := (setup M (DB X R) (Y ⊕ M) n src).run T
    let i := start (Sum.inr (Classical.arbitrary M) : Y ⊕ M) (Classical.arbitrary M,z,(fun _ => none : DB X R)) n
    prepared (G.trans (first t fit)) i = (Branch.compile t fit (emptyInit ψ) unit).plan.input := by
  rw [branch_input]
  change first t fit (prepared ((setup M (DB X R) (Y ⊕ M) n src).run T)
    (start (Sum.inr (Classical.arbitrary M) : Y ⊕ M) (Classical.arbitrary M,z,(fun _ => none : DB X R)) n)) = _
  rw [prefix_prepared,init,bank_empty]

attribute [-instance] Classical.typeDecidableEq
section
variable {D S C : Type} {u c : ℕ}
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)] [Fintype C]
local notation "Cells" => D × M × S
local notation "Hist" => (Z ⊕ Option (D × M × S)) ⊕ M
attribute [local instance 2000] Classical.typeDecidableEq

theorem controller_readout (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)
    (s : Slot u c → S) (coins : Exchange.Coins (Slot u c) D M S C) (ct : Slot u c → C)
    (src : Shared.Circuit p Z) (T : Table p) (z : Z) (init : prepared (src.run T) z = ψ)
    (m : Slot u c → M) (mode : Public.Mode) :
    let V := Transport.context pk fb enc pad s coins ct
    let t := Transport.realize V a []
    let fit := Transport.fits V paired [] cap le_rfl
    let plan := (Transport.controller pk fb enc pad a ψ unit paired cap s coins ct).plan
    let G := (setup M (DB Cells R) Hist (Transport.height a) src).run T
    let i := start (Sum.inr (Classical.arbitrary M) : Hist) (Classical.arbitrary M,z,(fun _ => none : DB Cells R))
      (Transport.height a)
    Hybrid.win (Public.readout {plan with U := G.trans (first t fit), initial := i} m mode) =
      Hybrid.win (Public.readout plan m mode) := by
  apply replace_readout
  unfold Transport.controller
  exact branch_prepared _ _ ψ _ src T z init

end
end
end Frodo.Security.SeedOnly.Prep
