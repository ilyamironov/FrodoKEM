import MonitorLogic
import PrepLift
import SeededGame

/-! Compile an ordered list of probes into a single oracle program.
The second sweep reuses the same code in reverse. -/
namespace Frodo.Security.SeedOnly.Assembly
open QuantumPuncture QuantumPuncture.Rewind SparseDB RewindAmplify
open Frodo Figure5Expansion PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
variable {p : Profile} {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
open private Flag.write from SecurityProofs.Quantum.RewindFlag

structure Instruction (p : Profile) (K : Type) [Fintype K] where
  pre : Program p K
  post : Program p K
  event : Finset K

abbrev Joint (t : ℕ) (K : Type) := Flag.Joint (Fin (2*t+1)) K

def Instruction.emit (a : Instruction p K) (t j : ℕ) : Program p (Joint t K) :=
  .seq (.seq (a.pre.reserve (Option (Fin (2*t+1))))
    (.block (.fixed (Flag.write a.event (Fin.ofNat (2*t+1) j)))))
    (a.post.reserve (Option (Fin (2*t+1))))

def circuit (t : ℕ) : List (Instruction p K) → ℕ → Program p (Joint t K)
  | [], _ => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | a::as, j => .seq (a.emit t j) (circuit t as (j+1))

structure Cell (p : Profile) (K : Type) [Fintype K] where
  before : Program p K
  test : Program p K
  oracle : Program p K
  ready : Finset K

def Cell.forward (a : Cell p K) : Instruction p K :=
  ⟨.seq a.before a.test, .seq (.inverse a.test) a.oracle, a.ready⟩

def Cell.reverse (a : Cell p K) : Instruction p K :=
  ⟨.seq (.inverse a.oracle) a.test, .seq (.inverse a.test) (.inverse a.before), a.ready⟩

structure Script (p : Profile) (K : Type) [Fintype K] where
  initial : K
  boot : Program p K
  cells : List (Cell p K)
  decide : Program p K
  event : Finset K

def Script.middle (a : Script p K) : Instruction p K :=
  ⟨.seq (.seq a.decide (.block (.fixed (phase a.event)))) (.inverse a.decide),
    .block (.fixed (LinearIsometryEquiv.refl ℂ _)), ∅⟩

def Script.instructions (a : Script p K) : List (Instruction p K) :=
  a.cells.map Cell.forward ++ a.middle :: a.cells.reverse.map Cell.reverse

def Script.compile (a : Script p K) (t : ℕ) : Wire.OracleMonitor p (Joint t K) :=
  ⟨.seq (a.boot.reserve (Option (Fin (2*t+1)))) (circuit t a.instructions 0),
    (none,a.initial), Flag.hits _ _⟩

end
end Frodo.Security.SeedOnly.Assembly
