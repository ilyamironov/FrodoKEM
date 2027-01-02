import LaneFocus
import RoutePackedHold

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

open BitSparse.Read (plug plug_visible plug_history)
local notation "I" => Label p w d
local notation "V" => Control.visible (Base p w) (Entry p w) d
local notation "wt" => Physical.cost p w d
variable {L : Layout p m n} {e : Bool} {r : Label p w d → Register p n}
local notation "st" => staged L e r
local notation "mark₀" => Structural.Control.tag e false

open QuantumSparseStorage (asTable sparseRead SparseKet)
open StructPort.Measured (sourcePort targetPort)
variable (h : Tape p) (T : Table p)

theorem Ready.middle_on (ok : Ready L true r) (x : I) (hx : wt x ≤ m+1)
    (φ : State (Register p n)) (ψ : State I)
    (agree : ∀ y, wt y ≤ m+2 → φ (staged L true r y) = ψ y) :
    Assembly.gate h T (block L.middle) φ (staged L true r x) =
      BitSparse.Read.meaning h w d ψ x := by
  refine (ok.middle_at h T x φ).trans ?_
  let f := UniformGate.Placement.put (H:=Header p) L.bank (staged L true r x).2
  let s : State (Register p (SpaceBank p m)) :=
    WithLp.toLp 2 fun i => φ (f (Structural.Control.tag true false i))
  let y := (V x).2.1
  let a₀ := fun _ : Derive p => y.1 0
  let v : SparseKet (Derive p) (Seed p) (StructPort.Measured.V p) :=
    WithLp.toLp 2 fun i => s (StructPort.Route.live m a₀ cx (coding p) i.1 i.2)
  refine (StructPort.Route.query_ok h T m a₀ cx (coding p) s v (fun _ _ _ => rfl)
    (StructPort.Measured.stage y) (QuantumSparseStorage.encode (V x).2.2) hx).trans ?_
  rw [BitSparse.Read.meaning,BitSparse.Read.action]
  let u : State (Source.Wires p w × DB (Derive p) (Seed p)) := WithLp.toLp 2 fun i => ψ (plug d x i)
  change asTable (sparseRead (targetPort (fun _ => h (y.1 0))) v)
    (StructPort.Measured.stage y,(V x).2.2) = Frame.gRead (sourcePort h w) u (y,(V x).2.2)
  rw [SparseDB.read_eq]
  apply BitSparse.Packed.Hold.cells h m u _ y _ hx
  intro z db hs hz
  have ha : z.1 0 = y.1 0 := congrArg Prod.fst hs
  have ex : StructPort.Route.live m a₀ cx (coding p) (StructPort.Measured.stage z) (QuantumSparseStorage.encode db) =
      exposed m (plug d x (z,db)) := by
    simp only [exposed,plug_visible]
    unfold a₀
    rw [← ha]
    rfl
  change φ (f (Structural.Control.tag true false (StructPort.Route.live m a₀ cx (coding p)
    (StructPort.Measured.stage z) (QuantumSparseStorage.encode db)))) = ψ (plug d x (z,db))
  refine (congrArg (fun i => φ (f (Structural.Control.tag true false i))) ex).trans ?_
  refine (congrArg (fun i => φ i) (ok.transport x (z,db) hs)).trans ?_
  apply agree
  unfold Physical.cost SparseDB.recordWeight
  rw [Function.comp_apply,plug_visible]
  exact hz

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
