import SecurityProofs.Figure5.ResidualIdeal

/-! A uniform cell has one buffer for each expansion tag. Only the
buffer belonging to the queried tag is used. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open Figure5Profile (Seed)
noncomputable section

abbrev Buffers (p : Profile) := Figure5Expansion.Row p .key × Figure5Expansion.Row p .enc
abbrev RawTable (p : Profile) := Seed p ⊕ Seed p → Buffers p

def unpack (p : Profile) (t : RawTable p) : Figure5Expansion.Table p
  | .key, s => (t (.inl s)).1
  | .enc, s => (t (.inr s)).2

end
end Frodo.Security.Figure5Matching
