import RouteBoardFields
import RouteBoardPayload
import RouteBoardSlot
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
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
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "X" => PublicGen.ofFamily a sz
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q (2*Q)
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Z" => Register p N × Aux p U × Port p × P
local notation "M" => 2*(Q+Q)+2
local notation "D" => placeWidth a sz j
local notation "board₀" => Port p × Bank p U × P
local notation "anc" => (fun r : board₀ => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "pack" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs

/-- The scan address is a tagged sum. The expansion branch carries
    a seed in the final field of the encoding. -/
def tagIndex (p : Profile) : Fin (keyBits p) :=
  Fin.castAdd (8*p.seedSEBytes + 8*p.seedSEBytes) (0 : Fin 1)

def dstIndex (p : Profile) (k : Fin (8*p.seedSEBytes)) : Fin (keyBits p) :=
  Fin.natAdd 1 (Fin.natAdd (8*p.seedSEBytes) k)

open Compact.Placement

omit hu hc in
theorem addr_field (b : Fin (keyBits p)) :
    Access (layoutBoard a sz j).put (scanStart p U N + b.val)
      (fun x => publicAddr p x.2.2.2.1.1.1 b) := by
  rw [start_assoc]
  unfold layoutBoard
  apply Access.resize
  let tail := (tailMap p (WideRead.span p W Q S) ℓ).left (Placement.raw (rowBits p))
  let core := (tail.left (Placement.pins p W U Q)).left (addr (addressWidth p))
  have h : Access (publicAddr p) b.val (fun x => publicAddr p x b) := by
    refine ⟨b.isLt,?_⟩
    intro x k hk
    exact congrArg (publicAddr p x) (Fin.ext hk)
  let t := (h.first (Placement.raw (rowBits p))).first (Placement.raw M)
  exact (((t.first core.put).second (port p)).second (aux p U)).second (UniformGate.binary p N)

def tag : Fin (D+1) :=
  ⟨scanStart p U N + 0,Nat.lt_succ_of_lt (addr_field a sz j (tagIndex p)).fits⟩

def dst (k : Fin (8*p.seedSEBytes)) : Fin (D+1) :=
  ⟨scanStart p U N + (1+(8*p.seedSEBytes+k.val)),
    Nat.lt_succ_of_lt (addr_field a sz j (dstIndex p k)).fits⟩

/-- Typed action on the full scan board. -/
def step (i : Fin M) (x : board₀) : board₀ :=
  (x.1,x.2.1,SynthScan.feed (fun s => src s i) x.2.2)

omit hu hc in
theorem step_inv (i : Fin M) : Function.Involutive (step a j (caps:=caps) i) :=
  fun x => Prod.ext rfl (Prod.ext rfl (SynthScan.feed_inv (fun s => src s i) x.2.2))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
