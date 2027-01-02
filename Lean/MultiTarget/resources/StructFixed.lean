import StructFamily
import PhysEmit
import PhysFinite

/-! The uniform printer can be supplied for a fixed source list, fixed
dimensions and a fixed map from packets to blocks. Its transition table
is finite. This construction has no size bound as the dimensions vary. -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open MatrixOracle (Packet serial serial_exact serial_injective)
variable {u c : ℕ} (src : List (Source.Opcode p)) (work : ℕ)
    (localBlocks : Packet p u c → Pieces p w)

def fixedPrinter : Printer
    (Physical.Printer.family p (fun _ => u) work src)
    (caps:=fun _ => c) (wires:=fun _ => w) (fun _ => localBlocks) :=
  letI := Physical.finite_public p u c
  let out := fun z => emit (localBlocks z) (4*(src.length+1)) ((src.length+1)+(src.length+1))
  { print := Physical.Printer.byInput (serial true) out (serial_exact true) serial_injective
    width := Physical.Printer.fixed (List.replicate w true) _
    time := Physical.Printer.byInputBound (serial true) out (serial_exact true) serial_injective }

theorem fixed_corresponds [NeZero u] [NeZero c] [LinearOrder (Derive p)]
    {X : Type} (base : X → Ietf.Primitives) (n : ℕ)
    (ok : Checked (Physical.Printer.family p (fun _ => u) work src)
      (caps:=fun _ => c) (wires:=fun _ => w) (fun _ => localBlocks) base n) :
    MatrixOracle.Corresponds (Physical.Printer.family p (fun _ => u) work src)
      (schedule _ _ (fixedPrinter src work localBlocks)) base n :=
  corresponds _ _ _ _ _ ok

end
end Frodo.Security.SeedOnly.UniformGate.Routed
