import DirectFlow
import DirectPrinterSource

/-! Decoder boundaries. A missing or unsupported feedback instruction
must fail. A target advance affects both the measurement and feedback.
The size-zero case uses the output of the finite source machine. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Regression
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Source
open Frodo.KEM (Profile)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable (p : Profile) (w u : ℕ) [NeZero u]

theorem incomplete :
    Flow.decode [.observe] (start p w u) = none := by
  rw [Flow.decode.eq_def]
  rfl

theorem unsupported :
    Flow.decode [.observe,.transform] (start p w u) = none := by
  rw [Flow.decode.eq_def]
  rfl

theorem targetFeedback :
    Flow.decode [.target,.observe,.x] (start p (w+1) u) =
      some (.observe 1 .flip (.finish 1)) := by
  simp [Flow.decode,start,Translate.next,Flow.recognize,Flow.add]

theorem targetRun (T : Table p) :
    Source.run T [.target,.observe,.x] (start p (w+1) u) =
      (Flow.observe 1 .flip (.finish 1)).program T :=
  (Flow.decoded T _ _ _ (targetFeedback p w u)).1

theorem emptySeries (users : ℕ → ℕ) [NeZero (users 0)] (s : List Series.Kind)
    (keys : Fin (users 0) → Pub p) :
    Flow.decode ((Series.source p users s).uniform.machine.run 0 (sourceInput keys)
      (Series.g s 0)).output (start p 0 (users 0)) = some (.finish 0) := by
  rw [(Series.source_generated p users s 0 keys).2]
  change Flow.decode [] _ = _
  rw [Flow.decode]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Direct.Regression
