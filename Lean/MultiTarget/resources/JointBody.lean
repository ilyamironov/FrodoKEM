import JointBoard
import JointProgram
import OpcodeLiveCorrect
import JoinAssembly
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Free.Aux p U × Port p × P
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "aligned" => BitRecord.Select.aligned p
local notation "alg" => Free.prefixGate cx W Q k₀ ℓ (d:=2*Q) le_rfl z aligned le_rfl
local notation "emb" => fun x => Route.pad a sz j (Wired.embed a sz j z (initial p N,x))
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
attribute [local irreducible] placeWidth Route.pool

/-- The first stage is a list of elementary instructions. The suffix is a
sequence of local isometries and explicit raw-bus queries. The source family
is unrestricted. In particular this includes all request and observation
steps, on a shared coherent register with the guard still loaded. -/
def middle (mode : AddressWire.Mode p d₀) : Program p reg :=
  Item.combine mode flat (Item.weave (slots a sz j z) tags)

variable (h : Tape p) (T : Table p) {t : ℕ} (c : Coins p t)

theorem assembly {V : Unitary reg} {q : Bool → Unitary reg}
    (ok : Buses h T q) (sel : Flat.Correct a sz j z h T V) :
    Body a sz j z h T (V.trans (Item.eval q (Item.weave (slots a sz j z) tags))) := by
  obtain ⟨off,rest⟩ := OpcodeLive.prefix_correct a sz j z h T _ (weave_along a sz j z ok)
  exact (body_iff a sz j z h T sel off).mpr rest

theorem all_ideal :
    Body a sz j z h T (gate h T (middle a sz j z AddressWire.run)) := by
  change Body a sz j z h T ((gate h T (AddressWire.run flat)).trans
    (gate h T (Item.execute AddressWire.run (Item.weave (slots a sz j z) tags))))
  rw [Item.execute_logical]
  exact assembly a sz j z h T (logical_buses h T _) (Flat.ideal_correct a sz j z h T)

theorem all_seeded :
    Body a sz j z (PrivateCoins.eval c) T
      (gate (PrivateCoins.eval c) T (middle a sz j z (AddressWire.seeded c))) := by
  change Body a sz j z _ T (((AddressWire.compile c flat).run T).trans
    (gate (PrivateCoins.eval c) T (Item.execute (AddressWire.seeded c)
      (Item.weave (slots a sz j z) tags))))
  rw [Item.execute_seeded]
  exact assembly a sz j z _ T (seeded_buses c T _) (Flat.seeded_correct a sz j z T c)

open Control.Structural Physical
local notation "ht" => PrivateCoins.eval c
local notation "R" => Routed.Joint.programs a j (caps j) z ht T
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "lifted" => fun A i x => Route.pad a sz j (loaded a sz j z ht T A i x)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

theorem seeded_agrees (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    gate ht T (middle a sz j z (AddressWire.seeded c)) (sumState (lifted A i) v) =
      gate ht T (middle a sz j z AddressWire.run) (sumState (lifted A i) v) := by
  rw [(all_seeded a sz j z T c).superposition a sz j z ht T A ha i hi v hv,
    (all_ideal a sz j z ht T).superposition a sz j z ht T A ha i hi v hv]


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
