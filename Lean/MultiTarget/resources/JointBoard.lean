import JointCompile
import ReservePrice
import JoinParse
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

/-- The selector, scan buffer, and all non-participating wires are in
the same placement used by the elementary selection proof. -/
def store : Store p (d₀+1) B where
  put := emb
  work := by
    intro x y eq
    have inj : Function.Injective (Route.pad a sz j) := by
      rw [pad_eq]
      exact AddressWire.Install.injective _ _
    have e : emb x = emb y := Prod.ext rfl (Prod.ext rfl eq)
    exact congrArg Prod.snd (Wired.injective a sz j z (inj e))

/-- The suffix after the elementary selection. Its own selection case
is a no-op. No phase, tick, seed, or table enters its construction. -/
def suffix : List (Item reg) := (store a sz j z).lower alg

def slots := Item.normalize (suffix a sz j z)

theorem ordered : Item.calls (suffix a sz j z) = tags := by
  rw [suffix,Store.trace_lower,prefix_trace]
  rfl

theorem count : (slots a sz j z).length = 25 := by
  rw [slots,Item.normalize_length,ordered,tags_length]

theorem suffix_bound : (suffix a sz j z).length ≤ 60 + prefixFixed p W Q := by
  rw [suffix,Store.size_lower]
  simpa only [Nat.mul_one] using prefix_bound cx W Q k₀ ℓ (d:=2*Q) le_rfl z aligned le_rfl 5 5 1

theorem suffix_along {h : Tape p} {T : Table p} {q : Bool → Unitary reg}
    (ok : Buses h T q) :
    Along emb (gate h T alg) (Item.eval q (suffix a sz j z)) :=
  (store a sz j z).along ok alg

theorem weave_along {h : Tape p} {T : Table p} {q : Bool → Unitary reg}
    (ok : Buses h T q) :
    Along emb (gate h T alg) (Item.eval q (Item.weave (slots a sz j z) tags)) := by
  rw [slots,← ordered a sz j z,Item.eval_weave]
  exact suffix_along a sz j z ok


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
