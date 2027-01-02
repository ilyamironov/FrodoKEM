import StreamPrint
import UniformCCA
import MatSchedule
import RoutePrintClock

/-! The full adaptive source generator on matrix-oracle packet inputs.
This technology is independent of the number of users, workspace width,
choice of cache flag, source clock or opcode sequence. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

open Frodo.Security.SeedOnly.UniformGate
open Frodo.KEM (Profile)
variable {p : Profile} {u c w : ℕ → ℕ}

theorem serial_prefix (readCache : Bool) {i j : ℕ} (z : MatrixOracle.Packet p i j) :
    ∃ ys, MatrixOracle.serial readCache z = sourceInput z.1.keys ++ ys := by
  cases readCache <;> simp [MatrixOracle.serial,publicInput]

def sourcePrinter (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool) :
    Printer (fun n (z : MatrixOracle.Packet p (u n) (c n)) => MatrixOracle.serial readCache z)
      (fun n z => a.code n z.1.keys) :=
  Printer.ofPrefix (X:=fun n => MatrixOracle.Packet p (u n) (c n))
    (input:=fun _ z => MatrixOracle.serial readCache z) (u:=u)
    (α:=Source.Opcode p) (out:=a.code) (src:=fun _ => sourceInput) sizes.users (8*p.pkBytes) a.uniform (fun _ z => z.1.keys)
    (fun n z => (sourceInput_exact (p:=p) (u:=u n) z.1.keys).trans (Nat.mul_comm (u n) (8*p.pkBytes)))
    (fun _ z => serial_prefix readCache z)

def sourceUniform (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool) :
    Uniform (fun n (z : MatrixOracle.Packet p (u n) (c n)) => MatrixOracle.serial readCache z)
      (fun n z => a.code n z.1.keys) :=
  (sourcePrinter a sizes readCache).uniform

theorem sourceSpace_poly (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool) :
    Poly (fun n => (sourceUniform a sizes readCache).space n
      (inputSize p (u n) (c n) + (if readCache then u n*(p.n*(p.n*p.d)) else 0))) := by
  have h := inputSize_poly p sizes.polynomial.1 sizes.polynomial.2
  apply Uniform.space_poly
  apply Poly.add h
  cases readCache
  · exact Poly.const 0
  · exact sizes.polynomial.1.mul (Poly.const _)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
