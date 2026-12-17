import Selector.FigureSelection
import SourceSetup

/-! The Figure 5 selector uses the key tag only indirectly, through the
public keys. It can depend arbitrarily on the encryption tag. For the
purpose of the probability comparison we can evaluate its response law
after exposing that entire tag. This representation makes no assertion
about gate cost or efficient sampling. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Figure5Matching Figure5MeasuredMulti
open Frodo.KEM (Profile)
open GHS25.Selector.ClassicalAccess
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4800
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- No key-tag reads. Allow arbitrary dependence on the encryption tag. -/
def selCorrection (p : Profile) (u : ℕ) : ℝ :=
  let I := Fintype.card (Seed p)
  correction u I I 0 (min I (0+I)) ((u:ℝ)*table4 p) (table4 p)

abbrev Weight (p : Profile) (u : ℕ) :=
  Table p → (Fin u → Pub p) → G₁ p → (Fin u → Field p) → Fin u → ℝ

/-- Average only the public digest and the reduction's fallback coins.
The shared expansion and displayed keys remain fixed. -/
def selPublic {p : Profile} {u : ℕ} (w : Weight p u)
    (T : RawTable p) (pk : Fin u → Pub p) (i : Fin u) :=
  DeferredSampling.mean fun fb : Fin u → Field p =>
    DeferredSampling.mean fun g : G₁ p => w (unpack p T) pk g fb i

end
end Frodo.Security.SeedOnly.Wire
