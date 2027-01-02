import PulseWidth
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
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
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

structure Backend (p : Profile) [LinearOrder (Derive p)] where
  bits : ℕ
  gates : ℕ
  ok : ProfileGates p bits gates

namespace Backend
variable {U W C : ℕ → ℕ} (b : Backend p) (a : Source.Family p U W) (sz : Sizes U C)

abbrev room (sz : Sizes U C) := memory a sz b.bits
abbrev budget (C : ℕ → ℕ) := ticks a b.gates C
abbrev wires (sz : Sizes U C) (i : ℕ) := Stage.width a i (b.room a sz i)
theorem enough (i : ℕ) :
    allowance p (W i) (U i) (C i) (a.uniform.time i) ≤ b.room a sz i :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (spacious a sz b.bits i))

theorem fits (i : ℕ) : Stage.need a i (C i) ≤ b.room a sz i :=
  (Nat.le_add_right _ _).trans (b.enough a sz i)

variable [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]
def gatesAt (i : ℕ) : All a i (C i) (b.room a sz i) (limit a b.gates i) :=
  fun v => routines v b.ok (spacious a sz b.bits i)

def steps (sz : Sizes U C) (i : ℕ) : Stage.Steps a i (C i) (b.room a sz i) :=
  compile a i _ (b.enough a sz i) (b.gatesAt a sz i)
def blocks (sz : Sizes U C) : Routed.Blocks p U C (b.wires a sz) :=
  Stage.blocks a C (b.room a sz) (b.fits a sz) (b.steps a sz)

def tape (sz : Sizes U C) := Routed.words a (b.blocks a sz)
def parseAt (sz : Sizes U C) (i : ℕ) :=
  Stage.parsed a i (C i) (b.room a sz i) (b.fits a sz i) (b.steps a sz i)

include sz in
theorem okSteps (base : Ietf.Primitives) (i : ℕ) :
    Stage.Columns a i (C i) (b.room a sz i) (b.steps a sz i) :=
  columns a i _ (b.enough a sz i) (b.gatesAt a sz i) base

theorem checked {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    Routed.Checked a (b.blocks a sz) base i := by
  intro x
  exact Stage.checked a C (b.room a sz) (b.fits a sz) (b.steps a sz)
    (b.okSteps a sz (base x)) base i x

theorem corresponds {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Monitor.Corresponds a base i (b.parseAt a sz i) :=
  fun x => Stage.refines a i (C i) _ _ _ (b.okSteps a sz (base x) i) (base x)

theorem bounded :
    Stage.BoundedSteps a C (b.room a sz) (b.budget a C) (b.steps a sz) :=
  fun i v A j _ => compile_length a i _ (b.enough a sz i) (b.gatesAt a sz i) v A j

theorem step_local (i : ℕ) (v : Packet p (U i) (C i)) (A : Pass) (j : ℕ)
    (g) (hg : g ∈ b.steps a sz i v A j) : ∃ l, g = Op.localGate l := by
  obtain ⟨l,_,e⟩ := List.mem_map.mp hg
  exact ⟨l,e.symm⟩

theorem typed (i : ℕ) (v : Packet p (U i) (C i)) :
    (parse (b.wires a sz i) (b.tape a sz i v)).cells.length = probes a i :=
  Routed.count _ _ _ _

end Backend
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
