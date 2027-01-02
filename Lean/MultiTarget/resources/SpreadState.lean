import SpreadWires
import SpreadValue
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool
local notation "reg" => AddressWire.Space p (width a sz j+1)

/-- Change only the typed answer. -/
def answer (x : board) (d : Ans) : board :=
  (x.1,x.2.1,x.2.2.1,d,x.2.2.2.2)

local notation "withAns" => answer a j (caps:=caps)
local notation "R" => Bits (M+1)
local notation "line" => tmp a sz j

/-- In the proof a live register is determined by the original board,
    the running XOR answer, and a vector of partial prefixes. -/
def state (x : board) (d : Ans) (b : R) : reg :=
  let y := E (withAns x d)
  (y.1,y.2.1,Function.extend line b y.2.2)

local notation "F" => state a sz j z

theorem partial_read (x : board) (d : Ans) (b : R) (k : Fin (M+1)) :
    (F x d b).2.2 (line k) = b k :=
  (tmp_inj a sz j).extend_apply _ _ _

theorem far_read (x : board) (d : Ans) (b : R) (r : Fin (width a sz j+1))
    (far : ∀ k, r ≠ line k) : (F x d b).2.2 r = (E (withAns x d)).2.2 r :=
  Function.extend_apply' _ _ _ (not_exists.mpr fun k => (far k).symm)

theorem zero_state (x : board) (d : Ans) : F x d (fun _ => false) = E (withAns x d) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun r => ?_))
  by_cases e : ∃ k, r = line k
  · obtain ⟨k,rfl⟩ := e
    rw [partial_read,clean]
  exact far_read a sz j z _ _ _ r (not_exists.mp e)

theorem partial_only (x : board) (d : Ans) (b : R) (k : Fin (M+1)) (v : Bool)
    (r : Fin (width a sz j+1)) (far : r ≠ line k) :
    (F x d (Function.update b k v)).2.2 r = (F x d b).2.2 r := by
  by_cases e : ∃ l, r = line l
  · obtain ⟨l,rfl⟩ := e
    rw [partial_read,partial_read,Function.update_of_ne (fun h => far (congrArg line h))]
  rw [far_read _ _ _ _ _ _ _ _ (not_exists.mp e),far_read _ _ _ _ _ _ _ _ (not_exists.mp e)]

theorem answer_only (x : board) (d d' : Ans) (r : Fin (width a sz j+1))
    (far : ∀ k, r ≠ out a sz j k) :
    (E (withAns x d')).2.2 r = (E (withAns x d)).2.2 r := by
  revert far
  refine Fin.addCases (m:=N₀+K₀) (n:=D+1) ?_ ?_ r
  · intro t _
    simp only [label,pad,extend,Physical.Suffix.low]
  · intro t ht
    change (E (withAns x d')).2.2 (A t) = (E (withAns x d)).2.2 (A t)
    simp only [label,pad,read_board]
    exact outside a sz j z (withAns x d) (withAns x d') rfl rfl rfl rfl t (fun k e => ht k (congrArg A e))

theorem state_only (x : board) (d d' : Ans) (b : R) (r : Fin (width a sz j+1))
    (rt : r ≠ tag a sz j) (far : ∀ k, r ≠ target a sz j k) :
    (F x d' b).2.2 r = (F x d b).2.2 r := by
  by_cases e : ∃ k, r = line k
  · obtain ⟨k,rfl⟩ := e
    rw [partial_read,partial_read]
  rw [far_read _ _ _ _ _ _ _ _ (not_exists.mp e),far_read _ _ _ _ _ _ _ _ (not_exists.mp e)]
  apply answer_only
  intro k
  refine Fin.addCases (m:=1) (n:=B) ?_ (fun l => far l) k
  intro l
  rw [show l = 0 from Subsingleton.elim _ _]
  exact rt


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
