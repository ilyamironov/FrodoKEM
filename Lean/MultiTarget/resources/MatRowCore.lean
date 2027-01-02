import AlgebraicIetfRefinement

/-! The public generator returns algebraic residues indexed by seed, row and column. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo
open Frodo.KEM (Profile)
noncomputable section
abbrev Matrix (p : Profile) := Algebraic.Mat p.d p.n p.n
abbrev Oracle (p : Profile) := Ietf.Bytes 16 → Matrix p

def ofBase (p : Profile) (base : Ietf.Primitives) : Oracle p :=
  fun s => AlgebraicIetf.ofWords (Ietf.Gen p base s)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
