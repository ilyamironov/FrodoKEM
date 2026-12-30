import PhysPlan
import PhysChallenge
import PhysHeight
import UniformBridge

/-! The physical schedule refines the reference controller for each
completion of its public inputs. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a : ℕ}
open Source PrivateCoins Assembly
open RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open QuantumDecapInstrument.Sequence GHS5
variable [NeZero u] (cx : Address (Derive p) a) (k : ℕ)
  (T : Table p) (i : Fin (w+1)) (xs : List (Translate.Command w))
  (g : G₁ p) (past : History p u c) (pk fb : Fin u → Field p)
  (enc : Field p → Field p → Seed p → Body p) (pad : Field p → Equiv.Perm (Field p))
  (src : List (Opcode p)) (hs : Simple src) (r : Cursors p w u)
  (unit : ‖(EuclideanSpace.single (Source.blank p w false) 1 : State (Wires p w))‖ = 1)
  (paired : Transport.Paired (Wire.emit g (Parallel.compile (Source.run T src r)) past)) {q d : ℕ}
  (cap : Bounded (Wire.emit g (Parallel.compile (Source.run T src r)) past) Finset.univ q q d)
  (s : (GHS5.Slot u c) → Salt p) (aux : Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p))
  (body : (GHS5.Slot u c) → Body p) (h : Tape p) (m : (GHS5.Slot u c) → Field p)


include hs cx in
theorem reply_columns
    (ok : replies (fun j => ((body j,s j),aux.2.2.2 j)) src r past = some (xs,i)) :
    Columns pk fb enc pad (Wire.emit g (Parallel.compile (Source.run T src r)) past)
      (EuclideanSpace.single (Source.blank p w false) 1) unit paired cap s aux body h T m
      (parse (size p w a (q+d) k) (Assembler.emit (listing p a (q+d) k xs i))) := by
  unfold Columns Transport.controller
  let V := Transport.context pk fb enc pad s aux body
  exact parts_of_sequence Prod.fst cx k h T m i xs _ _
    (simple_height T src r g past hs) (replies_realize T src r g past V xs i ok [])
    (Transport.fits V paired [] cap le_rfl) (empty_unit _ unit)
end
end Frodo.Security.SeedOnly.UniformGate.Physical
