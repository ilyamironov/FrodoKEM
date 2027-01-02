import CollectCorrect
import CollectFetch
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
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
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => p.secBytes*8
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "seed₀" => PrivateCoins.eval coin
local notation "V₀" => fun xs => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => fun xs => Shared.Circuit.run T (AddressWire.compile coin xs)
local notation "bank₀" => fun b x => E (clear p,b,x)
local notation "row₀" => fetch a sz j z i
local notation "key₀" => (Sum.inl (Wire.PublicData.keys (Prod.fst z) i) : Figure5QuantumCPA.Addr p)

/-- XOR a digest into the specified user, leaving every other row alone. -/
def deposit {p : Profile} {u : ℕ} (i : Fin u) (v : Bits (p.secBytes*8)) (b : Bank p u) :
    Bank p u := fun l => if l = i then QROM.wordXor (b l) v else b l

/-- The middle CNOTs may change the bank. The direct port still uncomputes
    against that new bank in both executions. -/
theorem fetch_correct (b : Bank p U) (x : P) :
    Moves (V₀ row₀) (bank₀ b x) (bank₀ (deposit i (digest z h i) b) x) ∧
    Moves (V₁ row₀) (bank₀ b x) (bank₀ (deposit i (digest z seed₀ i) b) x) := by
  obtain ⟨first,first'⟩ := Present.enter_correct a sz j z i h T coin b x
  have mid := logical a sz j z i h T ((key₀,digest z h i),b,x)
  have mid' := seeded a sz j z i T coin ((key₀,digest z seed₀ i),b,x)
  have last := (Present.leave_correct a sz j z i h T coin (deposit i (digest z h i) b) x).1
  have last' := (Present.leave_correct a sz j z i h T coin (deposit i (digest z seed₀ i) b) x).2
  dsimp only [fetch]
  rw [AddressWire.run_append,AddressWire.run_append,
    AddressWire.compile_append,AddressWire.compile_append]
  exact ⟨(first.next mid).next last,(first'.next mid').next last'⟩

private theorem add_row {p : Profile} {u c : ℕ} (z : Packet p u c) (h : Tape p)
    (i : Fin u) (is : List (Fin u)) (fresh : i ∉ is) (b : Bank p u) :
    patch z h is (deposit i (digest z h i) b) = patch z h (i::is) b := by
  funext l
  by_cases e : l = i
  · subst l; simp [deposit,patch,fresh]
  · simp [deposit,patch,e]

/-- The same physical order works with any list of distinct users. -/
theorem rows_correct (is : List (Fin U)) (nd : is.Nodup) (b : Bank p U) (x : P) :
    let ops := is.flatMap (fetch a sz j z)
    Moves (V₀ ops) (bank₀ b x) (bank₀ (patch z h is b) x) ∧
    Moves (V₁ ops) (bank₀ b x) (bank₀ (patch z seed₀ is b) x) := by
  dsimp only
  induction is generalizing b with
  | nil =>
    have emp (v : Tape p) : patch z v [] b = b := by funext k; simp [patch]
    rw [emp,emp]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨first,first'⟩ := fetch_correct a sz j z k h T coin b x
    have more := (ih tail (deposit k (digest z h k) b)).1
    have more' := (ih tail (deposit k (digest z seed₀ k) b)).2
    rw [add_row _ _ _ _ fresh] at more more'
    rw [List.flatMap_cons,AddressWire.run_append,AddressWire.compile_append]
    exact ⟨first.next more,first'.next more'⟩

local notation "all₀" => pass a sz j z

theorem pass_correct (b : Bank p U) (x : P) :
    Moves (V₀ all₀) (bank₀ b x) (bank₀ (patch z h (List.finRange U) b) x) ∧
    Moves (V₁ all₀) (bank₀ b x) (bank₀ (patch z seed₀ (List.finRange U) b) x) :=
  rows_correct a sz j z h T coin _ (List.nodup_finRange U) b x


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
