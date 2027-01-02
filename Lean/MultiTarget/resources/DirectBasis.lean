import DirectRetain
import DirectEventHardware
import DirectLine
import UniformBasis

/-! Parsed readout blocks meet the column condition used by the original
controller. The new layout retains every original wire and adds
the staged inputs, a zero destination and clean scratch bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (m : Slot u c → Field p) (b : Field p)
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
open PrivateCoins Assembly StructPort.Route
variable [NeZero u] (e : Physical.Entry p w) (i : Option ℕ) (ops : List (Opcode p))
  {weight : Physical.Label p w n → ℕ} {cap : ℕ}

variable {r : ℕ} (L : Layout weight cap (Register p r))

def inputs (x : Physical.Label p w n) := packed (original V m b x) e x

def Test (h : Tape p) (T : Table p) (E : Finset (Physical.Label p w n)) : Prop :=
  let d := compileRead u c n e i ops
  let D := d.retain r
  BasisTest (d.layout L (inputs V m b e)) E (gate h T (bootPos (D.tape p) D.positive))
    (probeBit p (D.place.dst ()))

theorem basis (h : Tape p) (T : Table p) (E : Finset (Physical.Label p w n))
    (event : ∀ x, read V m b e i ops x = true ↔ x ∈ E) :
    Test V m b e i ops L h T E :=
  (compileRead u c n e i ops).basis L (inputs V m b e) h T E event

theorem tests (h : Tape p) (T : Table p) (g : G₁ p) {q k : ℕ}
    (fit : ((Transport.realize V (source u c T g ops w) []).lower b).Fits n q k) :
    let S := Control.build e _ n q k fit
    Test V m b e none ops L h T S.event ∧
      ∀ j : Fin q, Test V m b e (some j.val) ops L h T ((S.body j).probe.layer m).marked := by
  dsimp only
  constructor
  · exact basis V m b e none ops L h T _ (fun x => (readouts V m b T g ops e x fit).1)
  · intro j
    refine basis V m b e _ ops L h T _ ?_
    intro x
    exact ((readouts V m b T g ops e x fit).2 j).trans (by simp [Probe.layer])

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
