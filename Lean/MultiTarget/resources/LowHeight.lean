import StructExpr

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open NormalForm.BitCircuit

/-- Maximum number of LUTs along a root-to-leaf path. -/
def height {I : Type} : Expr I → ℕ
  | .var _ | .bit _ => 0
  | .lut _ a b c => max (height a) (max (height b) (height c)) + 1

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
