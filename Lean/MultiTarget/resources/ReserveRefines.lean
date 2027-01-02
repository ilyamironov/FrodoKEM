import ReserveBasis

/-! Register the public keys with the matrix oracle and obtain an
adaptive monitor for a packet-indexed body on the extended register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Control.Structural Physical Physical.HeaderGate
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open AddressWire.Install (Moves)
open AddressWire.Factory (Block)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option pp.maxSteps 430
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open QuantumDecapInstrument.Sequence GHS5
variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "Z" => Physical.emptyEntry p W
local notation "E" => Detector.layout a sz j z h T
local notation "D" => placeWidth a sz j
local notation "D₁" => Route.width a sz j
local notation "e" => Route.pad a sz j
local notation "base₀" => (fun y => e (Layout.label E y))
local notation "load₀" => (fun A i y => e (loaded a sz j z h T A i y))
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "reg" => AddressWire.Space p (D₁+1)
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))
attribute [local irreducible] placeWidth Route.pool

local notation "cap" => caps j
variable (b : Packet p (users j) (caps j) →
    Program p (AddressWire.Space p (Route.width a sz j+1)))

def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) :=
  let pkt : Packet p U cap := (data,MatrixOracle.registered A data.keys)
  schedule a sz j pkt AddressWire.run (b pkt)

def Correct : Prop :=
  ∀ pkt priv table, Join.Body a sz j pkt priv table (gate priv table (b pkt))

theorem columns (base : Ietf.Primitives) (data : Wire.PublicData p U cap)
    (ok : Correct a sz j b) :
    let g := (splitTape p h).1
    let pk := data.keys
    let task := (a.strategy j T).play pk
    let wit := cfg (u:=U) base cap (fun _ => (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0),T,g)
    let enc := fun x => (pke p (primitives p base T)).encrypt (pk (digestOwner p (g ∘ pk) x))
    UniformGate.Columns (g ∘ pk) data.fallback enc TwoMarks.pad
      (Wire.emit g (Parallel.compile task) (Hist.empty (limit:=cap)))
      ((a.strategy j T).initial pk) ((a.strategy j T).unit pk) (parallel_paired g task _)
      (parallel_bound wit task Q Q Q (a.fit j T pk)) data.salt
      ((splitTape p h).2.1,(splitTape p h).2.2,data.pads) data.body
      h T data.candidate (build a sz j b (ofBase p base) data) := by
  intro g pk task wit enc
  let pkt := (data,MatrixOracle.registered (ofBase p base) pk)
  have checked := logical_basis a sz j pkt h T (b pkt) base (ok pkt h T)
  unfold enc
  rw [← MatrixOracle.reencrypt_eq]
  exact ⟨_,checked⟩

theorem corresponds {Y : Type} (base : Y → Ietf.Primitives) (ok : Correct a sz j b) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz j b) := by
  intro x v salts aux body m
  let data : Wire.PublicData p U cap :=
    ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,salts,aux.2.2,body,m⟩
  let table := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let privateTable := (splitTape p).symm (g,aux.1,aux.2.1)
  have done := columns a sz j privateTable table b (base x) data ok
  dsimp only at done
  unfold privateTable at done
  rw [Equiv.apply_symm_apply] at done
  exact done

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
