import DirectParts

/-! The gate list works for every possible completion in the original game. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open Physical RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
open Games QuantumDecapInstrument.Sequence Wire
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open SparseDB

open GHS5

variable (T : Table p) (a : Flow w)
  (g : G₁ p) (past : History p u c) (pk fb : Fin u → Field p)
  (enc : Field p → Field p → Seed p → Body p) (pad : Field p → Equiv.Perm (Field p))
  (t : Act p w u) (ht : t = a.program T)
  (unit : ‖(EuclideanSpace.single (Source.blank p w false) 1 : State (Wires p w))‖ = 1)
  (paired : Transport.Paired (Wire.emit g (Parallel.compile t) past))
  (cap : Bounded (Wire.emit g (Parallel.compile t) past) Finset.univ q q d)
  (s : (GHS5.Slot u c) → Salt p) (aux : Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p))
  (body : (GHS5.Slot u c) → Body p) (h : PrivateCoins.Tape p) (m : (GHS5.Slot u c) → Field p)

def encode (p : Profile) (g : ℕ) (a : Flow w) :=
  Assembler.emit (Board.listing p (g+g) (Board.room p w a.count (g+g)) a)

include ht in
theorem flow_columns :
    Columns pk fb enc pad (Wire.emit g (Parallel.compile t) past)
      (EuclideanSpace.single (Source.blank p w false) 1) unit paired cap s aux body h T m
      (parse (Board.wires p w a.count (q+d))
        (Assembler.emit (Board.listing p (q+d) (Board.room p w a.count (q+d)) a))) := by
  subst t
  unfold Columns Transport.controller
  let V := Transport.context pk fb enc pad s aux body
  exact Board.parts_of_flow Prod.fst h T m a _ (a.agrees T g past V _) (a.quiet T g past V _)
    _ (a.height T g past) (Transport.fits V paired [] cap le_rfl) (empty_unit _ unit)

end
end Frodo.Security.SeedOnly.UniformGate.Direct
