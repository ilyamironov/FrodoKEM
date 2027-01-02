import RouteRefines
import RoutePrintFamily

/-! A single finite description machine for fixed dimensions and a fixed
adaptive source. For general families separate the two varying streams
from the time certificate, which is constructed automatically. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

variable {X : Type} (base : X → Ietf.Primitives)
namespace Fixed
variable (u c w : ℕ) [NeZero u] [NeZero c] (src : List (Source.Opcode p))

abbrev srcFamily := Physical.Printer.family p (fun _ => u) w src
abbrev width := Joint.wires (srcFamily u w src) 0 c
def blocks : Blocks p (fun _ => u) (fun _ => c) (fun _ => width u c w src) :=
  fun _ => pieces (srcFamily u w src) 0 c

def printer : Routed.Printer (srcFamily u w src) (blocks u c w src) :=
  fixedPrinter src w (pieces (srcFamily u w src) 0 c)

def machine := Routed.schedule (srcFamily u w src) (blocks u c w src) (printer u c w src)

theorem valid (i : ℕ) :
    Checked (srcFamily u w src) (blocks u c w src) base i :=
  Joint.checked (caps:=fun _ => c) (srcFamily u w src) base 0

theorem corresponds (i : ℕ) :
    MatrixOracle.Corresponds (srcFamily u w src) (machine u c w src) base i :=
  Routed.corresponds _ _ _ _ (printer u c w src) (valid base u c w src i)

def dimensions (u c : ℕ) : Sizes (fun _ => u) (fun _ => c) :=
  ⟨Physical.Printer.fixed (List.replicate u true) _,Physical.Printer.fixed (List.replicate c true) _⟩

theorem preservation :
    (∀ i, MatrixOracle.Corresponds (srcFamily u w src) (machine u c w src) base i) ∧
    (Poly (MatrixOracle.time (dimensions u c) (srcFamily u w src) (machine u c w src) (fun _ => 0)) ∧
     Poly (MatrixOracle.space (dimensions u c) (srcFamily u w src) (machine u c w src) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time (dimensions u c) (srcFamily u w src) (machine u c w src)
      (amplify (srcFamily u w src))) ∧
     Poly (MatrixOracle.space (dimensions u c) (srcFamily u w src) (machine u c w src)
      (amplify (srcFamily u w src)))) :=
  Routed.preservation _ _ _ (dimensions u c) (printer u c w src) (valid base u c w src)
end Fixed

section
variable {caps : ℕ → ℕ} [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
  (width : Uniform (fun _ (_ : Unit) => []) (fun i _ => List.replicate (familyWidth a caps i) true))
  (print : Uniform (fun _ => MatrixOracle.serial true) (Routed.words a (blocksFor a caps)))

def schedule :=
  Routed.schedule a (blocksFor a caps) (Routed.Printer.ofUniform _ _ width print)

theorem preservation (sz : Sizes users caps) :
    (∀ i, MatrixOracle.Corresponds a (schedule a width print) base i) ∧
    (Poly (MatrixOracle.time sz a (schedule a width print) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (schedule a width print) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (schedule a width print) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (schedule a width print) (amplify a))) :=
  Routed.preservation _ _ _ sz (Routed.Printer.ofUniform _ _ width print) (checked a base)
end

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
