import SpreadSweep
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

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "op₀" => code a sz j
local notation "V₀" => Assembly.gate h T (AddressWire.run op₀)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin op₀)
local notation "next₀" => step a j (caps:=caps)
local notation "sem" => semantic a j (caps:=caps)

theorem untouched (x : board) (r : Fin (width a sz j+1)) (far : ∀ k, r ≠ out a sz j k) :
    (E (next₀ x)).2.2 r = (E x).2.2 r :=
  answer_only a sz j z x x.2.2.2.1 (next₀ x).2.2.2.1 r far

theorem seeded (x : board) : Moves V₁ (E x) (E (next₀ x)) := by
  rw [elementary_seeded _ (elementary a sz j)]
  exact logical a sz j z _ T x

theorem restore (x : board) :
    Moves V₀ (E (next₀ x)) (E x) ∧ Moves V₁ (E (next₀ x)) (E x) := by
  have log := logical a sz j z h T (next₀ x)
  have phy := seeded a sz j z T coin (next₀ x)
  rw [step_inv a j (caps:=caps) x] at log phy
  exact ⟨log,phy⟩

theorem column (x : board) :
    prepared V₀ (pad a sz j (packed₀ x)) = Loader.vector (pad a sz j (packed₀ (next₀ x))) ∧
    prepared V₁ (pad a sz j (packed₀ x)) = Loader.vector (pad a sz j (packed₀ (next₀ x))) :=
  ⟨(logical a sz j z h T x).column,(seeded a sz j z T coin x).column⟩

/-- Agreement on the entire image of the typed board, including
    superpositions and inputs with arbitrary existing answer bits. -/
theorem along :
    Along packed₀ sem (Assembly.gate h T (SelectScan.spread a sz j z)) ∧
    Along E sem V₀ ∧ Along E sem V₁ := by
  refine ⟨original a sz j z h T,?_,?_⟩
  · intro s t eq x
    exact ((restore a sz j z h T coin x).1 t).trans (eq (next₀ x))
  · intro s t eq x
    exact ((restore a sz j z h T coin x).2 t).trans (eq (next₀ x))


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
