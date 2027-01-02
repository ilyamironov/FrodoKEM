import StructGame

/-! Instantiate the reference agreement at the original uniform family's
public test. Both readout modes and all completions of the oracles. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
section Full
set_option maxHeartbeats 450000
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
variable {p : Profile} {users work : ℕ → ℕ}
def generatedScore (f : Source.Family p users work)
    (i : ℕ) [NeZero (users i)] (cmax : ℕ) [NeZero cmax] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (v : GHS5.Slot (users i) cmax → Rich p)
    (salts : GHS5.Slot (users i) cmax → Salt p) (coins : Shared.Coins p (users i) cmax)
    (ct : GHS5.Slot (users i) cmax → Body p) (msg : GHS5.Slot (users i) cmax → Field p)
    (mode : Public.Mode) : ℝ :=
  let pubs : Fin (users i) → Pub p := fun j => (v (j,0)).1
  let T := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let fb : Fin (users i) → Field p := fun j => (v (j,0)).2.2.2
  let dig := g ∘ pubs
  let enc := fun y => (pke p (primitives p base T)).encrypt (pubs (digestOwner p dig y))
  let d := f.uniform.time i
  evaluate (u:=users i) (c:=cmax) (Z:=Source.Wires p (work i)) dig fb enc TwoMarks.pad (Source.Adaptive.program f i cmax pubs T g)
    ((f.strategy i T).initial pubs) salts coins ct msg d (4*d) mode

variable (f : Source.Family p users work)
    (i : ℕ) [NeZero (users i)] (cmax : ℕ) [NeZero cmax] [LinearOrder (Derive p)]
    (base : Ietf.Primitives)
variable (v : GHS5.Slot (users i) cmax → Rich p) (salts : GHS5.Slot (users i) cmax → Salt p) (coins : Shared.Coins p (users i) cmax)
    (ct : GHS5.Slot (users i) cmax → Body p) (msg : GHS5.Slot (users i) cmax → Field p) (mode : Public.Mode)


theorem generatedScore_eq :
    generatedScore f i cmax base v salts coins ct msg mode =
      Hybrid.win (publicTest base (f.strategy i) cmax (f.uniform.time i) (f.uniform.time i)
        (f.uniform.time i) (f.fit i) v salts coins ct msg mode) := by
  unfold generatedScore
  dsimp only
  rw [Source.Adaptive.generated]
  exact evaluate_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (Source.Adaptive.timed_generated f i cmax _ _ _) mode
end Full
end
end Frodo.Security.SeedOnly.UniformGate.Routed
