import LowRoomBorrow
import FeedCircuit

/-! The seed shift fits in the original selector layout. The two
controls are computed into the first two borrowed selector wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Seed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open Mark.Route
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "D" => placeWidth a sz j
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
attribute [local irreducible] placeWidth

def borrow (k : Fin 2) : Fin N :=
  ⟨k.val, by have := Low.room_large p W U C Q; omega⟩

def temp (k : Fin 2) := Low.scratch a sz j (borrow a (caps:=caps) j k)
def present := Route.wire a sz j i (.slot (.inl ()))
def valid := Route.wire a sz j i (.slot (.inr (.inr (.inl ()))))
def sourceBit (k : Fin (8*p.seedSEBytes)) :=
  Route.wire a sz j i (.slot (.inr (.inr (.inr (BitSparse.Packed.reverseBytes _ k)))))

local notation "s₀" => Feed.tag a sz j
local notation "s₁" => present a sz j i
local notation "s₂" => valid a sz j i
local notation "f" => temp a sz j
local notation "read₀" => sourceBit a sz j i
local notation "write₀" => Feed.dst a sz j

def code : List (AddressWire.Instr p (D+1)) :=
  Feed.bundle p s₀ s₁ s₂ (f 0) (f 1) read₀ write₀

theorem good : Feed.Good s₀ s₁ s₂ (f 0) (f 1) read₀ write₀ := by
  have h := Feed.good a sz j i
  let A := boardAt (dataBits p U) (pool p U) (w:=D)
  have less {b c : Fin (D+1)} (e : A b < A c) : b < c :=
    Nat.lt_of_add_lt_add_left e
  refine ⟨?_,?_,less h.low,less h.flags,fun k => less (h.above k),
    fun k => less (h.below k),fun k => less (h.data k),?_⟩
  · change portWidth p + 0 < portWidth p + 1
    omega
  · change portWidth p + 1 < scanStart p U N + 0
    have := Low.room_large p W U C Q
    simp only [scanStart]
    omega
  · intro k l e; exact h.inj (congrArg A e)

theorem elementary : ∀ g ∈ code a sz j i, MarkGate.Elementary g :=
  Feed.bundle_elementary p (good a sz j i)

theorem length : (code a sz j i).length = Feed.gates p := by
  simp only [code,Feed.bundle,List.length_append,List.length_cons,List.length_nil,List.length_map,
    List.length_finRange,Feed.gates]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Seed
