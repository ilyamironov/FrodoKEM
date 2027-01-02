import DirectPrinterPlan
import MatScheduleGame

/-! From indexed gate sequences to one description machine, width and
clock, with the actual packet length. The matrix bank is configurable. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Indexed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Indexed
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w f : ℕ → ℕ} {d : ℕ}
open Assembler (literal ins instruction)

open MatrixOracle (Packet serial)
variable {u c : ℕ → ℕ} {P : Plan p w f}

namespace Plan.Printable

variable (a : P.Printable) (sz : Sizes u c)
  (width : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (w n) true))
  (cache : Bool)

def generator : Uniform (fun n => @serial p (u n) (c n) cache)
    (fun n z => Assembler.emit (P.listing n (serial cache z))) :=
  a.generate.uniform _ (fun n => inputSize p (u n) (c n) +
    (if cache then u n * (p.n*(p.n*p.d)) else 0))
    ((inputSize_poly p sz.polynomial.1 sz.polynomial.2).add
      ((sz.polynomial.1.mul (Poly.const (p.n*(p.n*p.d)))).of_le fun n => by split <;> omega))
    (fun _ z => MatrixOracle.serial_exact cache z)

def schedule : MatrixOracle.Schedule p u c w :=
  let m := a.generator sz cache
  ⟨cache,_,m.withClock.1,width,m.withClock.2⟩

theorem printed (n : ℕ) (z : Packet p (u n) (c n)) :
    let b := a.schedule sz width cache
    b.uniform.machine.emits n (serial cache z) (unaryValue b.boundGen n)
      (Assembler.emit (P.listing n (serial cache z))) := by
  dsimp only
  rw [unaryValue_eq]
  exact (a.schedule sz width cache).uniform.generates n z

theorem parsed (n : ℕ) (z : Packet p (u n) (c n)) :
    let b := a.schedule sz width cache
    parse (w n) (b.uniform.machine.run n (serial cache z) (unaryValue b.boundGen n)).output =
      Assembler.script (P.listing n (serial cache z)) := by
  dsimp only
  rw [(a.printed sz width cache n z).2, Assembler.parse_emit]

theorem preservation [LinearOrder (Derive p)] {v : ℕ → ℕ} (src : Source.Family p u v) {l : ℕ → ℕ}
    (h : Poly (fun n => 2^l n)) :
    Poly (MatrixOracle.time sz src (a.schedule sz width cache) l) ∧
    Poly (MatrixOracle.space sz src (a.schedule sz width cache) l) :=
  MatrixOracle.bounds sz src (a.schedule sz width cache) l h

end Plan.Printable
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Indexed
