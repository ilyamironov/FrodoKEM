import Selector.FigureBuffers

/-! Single encryption failure for the fixed key buffer and its
expectation over an independent encryption buffer. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open AdaptiveNoise DeferredSampling
open scoped Classical
noncomputable section

def bufferBad (p : Profile) (v w : Buffers p) : ℝ :=
  if Figure5Expansion.noiseBad p (readSlots p .key v.1) (readSlots p .enc w.2) then 1 else 0

def bufferRate (p : Profile) (v : Buffers p) : ℝ :=
  mean (fun w : Buffers p => bufferBad p v w)

end
end Frodo.Security.Figure5Matching
