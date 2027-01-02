import PulseSystem
import StageQueries
import RoutePoint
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

namespace Backend
variable {U W C : ℕ → ℕ} (b : Backend p) (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

variable (L : ℕ → ℕ)
abbrev tokens (sz : Sizes U C) := Stage.tokenBudget a C (b.room a sz) (b.budget a C)
abbrev blockSize (C : ℕ → ℕ) := Stage.blockBudget a C (b.budget a C)
abbrev calls (sz : Sizes U C) := Stage.callBudget a C (b.room a sz) (b.budget a C)
abbrev elapsed (sz : Sizes U C) := Stage.elapsed a C (b.room a sz) (b.budget a C) sz
abbrev space (sz : Sizes U C) := Stage.space a C (b.room a sz) (b.budget a C) sz

theorem stream_length (i : ℕ) (v : Packet p (U i) (C i)) :
    (b.tape a sz i v).length ≤ b.tokens a sz i :=
  Stage.stream_bound a C _ _ (b.fits a sz) _ (b.bounded a sz) i v

theorem lengths : Poly (b.wires a sz) ∧ Poly (b.tokens a sz) :=
  ⟨Stage.width_poly a _ (memory_poly a sz b.bits),
    Stage.token_poly a C _ _ sz.polynomial.1 sz.polynomial.2
      (memory_poly a sz b.bits) (ticks_poly a sz b.gates)⟩

theorem primitives (hl : Poly (fun i => 2 ^ L i)) :
    Poly (b.elapsed a sz L) ∧ Poly (b.space a sz L) :=
  Stage.primitives a C _ _ sz L (memory_poly a sz b.bits) (ticks_poly a sz b.gates) hl

theorem priced (i : ℕ) (A : MatrixOracle.Oracle p) (v : PublicData p (U i) (C i))
    (j : Fin (2^L i)) (seed : PrivateCoins.Coins p (b.calls a sz L i)) :
    let w := b.wires a sz i
    let t := probes a i
    let r := b.blockSize a C i
    let xs := b.tape a sz i (v,MatrixOracle.registered A v.keys)
    (setupTime sz a i + Stage.packetBudget p U C i + (Port.fill A v.keys).gates +
        (Routed.bootCost p w (Routed.depth a i) t r (L i) + UniformGate.rate p t w +
          physical w t (b.calls a sz L i) j.val xs) ≤ b.elapsed a sz L i) ∧
    (setupSpace sz a i + Stage.packetBudget p U C i +
        Routed.memory p w (Routed.depth a i) t r (L i) ≤ b.space a sz L i) :=
  Stage.charged a C _ _ sz L _ _ (b.bounded a sz) i A v j seed

theorem ports (i : ℕ) (A : MatrixOracle.Oracle p) (v : PublicData p (U i) (C i)) (h : Tape p) :
    let m := Assembly.emit (b.parseAt a sz i A) (probes a i) v
    (Port.fill A v.keys).gates = U i*p.n*rowPrice p ∧
    (m.program.lower h).queries = MatrixOracle.Circuit.expansionReads p ∧
    m.program.calls = MatrixOracle.Circuit.privateReads p :=
  Stage.queryCount a i (C i) _ _ _ (b.step_local a sz i) A v h

/-- For each size the tape also runs through a real binary-input machine.
The transition table of this witness depends on the size. -/
def atSize (sz : Sizes U C) (i : ℕ) : MatrixOracle.Schedule p U C (fun _ => b.wires a sz i) :=
  let g := Point.print sz i (b.tape a sz i)
  ⟨true,g.1,g.2.withClock.1,Physical.Printer.fixed (List.replicate (b.wires a sz i) true) _,
    g.2.withClock.2⟩

theorem emitted (i : ℕ) (v : Packet p (U i) (C i)) :
    (b.atSize a sz i).words i v = b.tape a sz i v :=
  Point.at_index sz i _ v

theorem built (i : ℕ) (A : MatrixOracle.Oracle p) :
    (b.atSize a sz i).build i A = b.parseAt a sz i A := by
  funext v
  rw [MatrixOracle.Schedule.build_eq,emitted]
  rfl

theorem machine {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Corresponds a (b.atSize a sz i) base i := by
  intro x
  rw [built]
  exact b.corresponds a sz base i x

theorem same_game {X : Type} (base : X → Ietf.Primitives) (x : X) (i : ℕ)
    (T : Table p) (v : Shared.Input p (U i) (C i)) (mode : Public.Mode) :
    setupTest a C i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
    (fullMachine ((b.atSize a sz i).fromMachine (probes a i) i (ofBase p (base x))) v).output T mode := by
  rw [MatrixOracle.Schedule.fromMachine_eq]
  exact MatrixOracle.Corresponds.at_input a _ (fun _ : Unit => base x) i (b.machine a sz (fun _ : Unit => base x) i) () T v mode

end Backend
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
