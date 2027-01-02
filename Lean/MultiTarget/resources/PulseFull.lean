import PulseExecution
import DispatchAdaptivePlace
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

/-! Concrete backend for every adaptive Source.Family. The packet, source
clock and logical work width may all vary. No leaf or readout hypotheses
are required. The two time bounds below start from a gate description. -/

def full (p : Profile) [LinearOrder (Derive p)] : Backend p where
  bits := Pulse.Fixed.room p
  gates := Pulse.Fixed.price p
  ok := fun z w q k hk v ok => Pulse.Fixed.realizeCode z w q k hk v ok

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

theorem full_columns (base : Ietf.Primitives) (i : ℕ) :
    Stage.Columns a i (C i) ((full p).room a sz i) ((full p).steps a sz i) :=
  (full p).okSteps a sz base i

theorem full_checked {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    Routed.Checked a ((full p).blocks a sz) base i :=
  (full p).checked a sz base i

theorem full_monitor {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Monitor.Corresponds a base i ((full p).parseAt a sz i) :=
  (full p).corresponds a sz base i

theorem full_machine {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Corresponds a ((full p).atSize a sz i) base i :=
  (full p).machine a sz base i

theorem full_execution {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i ((full p).parseAt a sz i)) ∧
    (Poly ((full p).wires a sz) ∧ Poly ((full p).tokens a sz)) ∧
    (∀ i v, ((full p).tape a sz i v).length ≤ (full p).tokens a sz i) ∧
    (Poly ((full p).elapsed a sz (fun _ => 0)) ∧ Poly ((full p).space a sz (fun _ => 0))) ∧
    (Poly ((full p).elapsed a sz (amplify a)) ∧ Poly ((full p).space a sz (amplify a))) :=
  ⟨full_monitor a sz base, (full p).lengths a sz, (full p).stream_length a sz,
    (full p).primitives a sz _ (Poly.const 1),
    (full p).primitives a sz _ (window_poly (probes_poly a))⟩

theorem full_priced (L : ℕ → ℕ) (i : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U i) (C i)) (j : Fin (2^L i))
    (seed : PrivateCoins.Coins p ((full p).calls a sz L i)) :
    let w := (full p).wires a sz i
    let t := probes a i
    let r := (full p).blockSize a C i
    let xs := (full p).tape a sz i (v,MatrixOracle.registered A v.keys)
    (setupTime sz a i + Stage.packetBudget p U C i + (Port.fill A v.keys).gates +
        (Routed.bootCost p w (Routed.depth a i) t r (L i) + UniformGate.rate p t w +
          physical w t ((full p).calls a sz L i) j.val xs) ≤ (full p).elapsed a sz L i) ∧
    (setupSpace sz a i + Stage.packetBudget p U C i +
        Routed.memory p w (Routed.depth a i) t r (L i) ≤ (full p).space a sz L i) :=
  (full p).priced a sz L i A v j seed

theorem full_ports (i : ℕ) (A : MatrixOracle.Oracle p) (v : PublicData p (U i) (C i)) (h : Tape p) :
    let m := Assembly.emit ((full p).parseAt a sz i A) (probes a i) v
    (Port.fill A v.keys).gates = U i*p.n*rowPrice p ∧
    (m.program.lower h).queries = MatrixOracle.Circuit.expansionReads p ∧
    m.program.calls = MatrixOracle.Circuit.privateReads p :=
  (full p).ports a sz i A v h

theorem full_game {X : Type} (base : X → Ietf.Primitives) (x : X) (i : ℕ)
    (T : Table p) (v : Shared.Input p (U i) (C i)) (mode : Public.Mode) :
    setupTest a C i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
    (fullMachine (((full p).atSize a sz i).fromMachine (probes a i) i (ofBase p (base x))) v).output
      T mode :=
  (full p).same_game a sz base x i T v mode

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
