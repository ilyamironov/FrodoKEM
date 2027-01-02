import LowLayout
import PublicPlacementWidth
import MarkConcrete
import MarkPinCount
import RouteCircuit

/-!
A dimension check for the original common register and the marker allocation
in the adaptive assembly at commit 888a835. The new tests also cover the
reused selector workspace, without assuming that a particular
source program reaches a selection at these parameters.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Free.AdaptiveWidthCheck
open Frodo Frodo.KEM
open Compact.Machine.Mark
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev profile : Profile := ⟨.l640, .standard, .shake⟩

/-- Work width from placeWidth_eq, for one user and one challenge. -/
noncomputable def original (w q : ℕ) : ℕ :=
  indexedBits profile w 1 1 q (SynthField.need profile w)
    (WideRead.Board.reserve profile w 1 1 q) + 1

theorem pool_exact : Route.pool profile 1 = 83789384698724382603211434806 := by
  have h := Examples.standard640 1
  change 78 * (2 * nodes profile 1 + 1) = 4357048004333667895366994563554 at h
  unfold Route.pool Route.routeBound
  omega

theorem prefix_exact : Route.offset profile 1 = 83789384698724382603217899387 := by
  rw [Route.offset, dataBits, pin_count, pool_exact]
  decide +kernel

theorem small_width : original 0 1 < 10^18 := by decide +kernel
theorem sample_width : original 32 64 < 10^24 := by decide +kernel

/-- Even the reserved pool alone cannot be injected into the entire original
work register at this point. Reusing wires over time or replacing the
evaluation strategy is still possible. -/
theorem no_full_pool_embedding :
    ¬ Nonempty (Fin (Route.pool profile 1) ↪ Fin (original 32 64)) := by
  rintro ⟨f⟩
  have le := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin, Fintype.card_fin, pool_exact] at le
  have h := sample_width
  omega

/-- Space occupied inside the already allocated selector. -/
def borrowed := 1*3 + 1*pinCount profile + Low.work 1

theorem borrowed_exact : borrowed = 6784586 := by decide +kernel

theorem borrowed_fits (w q : ℕ) :
    borrowed ≤ Source.Adaptive.Readout.Packed.Tick.Sweep.wires profile w 1 1 q (2*q) := by
  have h := Low.fits profile w 1 1 q
  rw [dataBits,pin_count] at h
  exact h

end Frodo.Security.SeedOnly.UniformGate.Free.AdaptiveWidthCheck
