import CollectPass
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
local notation "xs" => pass a sz j z
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)
local notation "bank₀" => fun b x => E (clear p,b,x)
local notation "is₀" => List.finRange U

theorem patch_twice {p : Profile} {u c : ℕ} (z : Packet p u c) (h : Tape p)
    (is : List (Fin u)) (b : Bank p u) : patch z h is (patch z h is b) = b := by
  funext i
  by_cases hi : i ∈ is <;> simp [patch,hi,QROM.wordXor_cancel]

theorem patch_clear {p : Profile} {u c : ℕ} (z : Packet p u c) (h : Tape p) :
    patch z h (List.finRange u) (Free.blank p u) = digest z h := by
  funext i k
  simp [patch,Free.blank,QROM.wordXor]

/-- Each pass is its own inverse on the whole bank when the same
    logical tape or the same seeded coefficients are used again. -/
theorem pass_restore (b : Bank p U) (x : P) :
    Moves V₀ (bank₀ (patch z h is₀ b) x) (bank₀ b x) ∧
    Moves V₁ (bank₀ (patch z seed₀ is₀ b) x) (bank₀ b x) := by
  have back := (pass_correct a sz j z h T coin (patch z h is₀ b) x).1
  have back' := (pass_correct a sz j z h T coin (patch z seed₀ is₀ b) x).2
  rw [patch_twice] at back back'
  exact ⟨back,back'⟩

theorem pass_clean (x : P) :
    let initial := bank₀ (Free.blank p U) x
    let logged := bank₀ (digest z h) x
    let actual := bank₀ (digest z seed₀) x
    Moves V₀ initial logged ∧ Moves V₀ logged initial ∧
    Moves V₁ initial actual ∧ Moves V₁ actual initial := by
  have fwd := pass_correct a sz j z h T coin (Free.blank p U) x
  have back := pass_restore a sz j z h T coin (Free.blank p U) x
  rw [patch_clear,patch_clear] at fwd back
  exact ⟨fwd.1,back.1,fwd.2,back.2⟩

/-- The semantic permutation acts on the bank and fixes the complete
    hardware state of the source machine. -/
def bankAction := SynthScan.invert
  (fun y : Bank p U × P => (patch z h is₀ y.1,y.2))
  (fun y => Prod.ext (patch_twice z h is₀ y.1) rfl)

local notation "orig" => fun y : Bank p U × P => packed₀ (clear p,y)
local notation "ext₀" => fun y : Bank p U × P => E (clear p,y)
local notation "spec₀" => bankAction a j z h
local notation "spec₁" => bankAction a j z seed₀

/-- Agreement with the old typed fetch loop on arbitrary superpositions
    of banks and hardware, with a clear private port. -/
theorem pass_along :
    Along orig spec₀ (Assembly.gate h T
      (SelectScan.fetchAll a sz j z AddressWire.run is₀)) ∧
    Along orig spec₁ (Assembly.gate seed₀ T
      (SelectScan.fetchAll a sz j z (AddressWire.seeded coin) is₀)) ∧
    Along ext₀ spec₀ V₀ ∧ Along ext₀ spec₁ V₁ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s v e y
    exact (SelectScan.fetchAll_at a sz j z h T _ (SelectScan.ideal_ports a sz j z h T)
      _ (List.nodup_finRange U) y.1 y.2 v).trans (e (patch z h is₀ y.1,y.2))
  · intro s v e y
    exact (SelectScan.fetchAll_at a sz j z seed₀ T _ (SelectScan.seeded_ports a sz j z T coin)
      _ (List.nodup_finRange U) y.1 y.2 v).trans (e (patch z seed₀ is₀ y.1,y.2))
  · intro s v e y
    exact ((pass_restore a sz j z h T coin y.1 y.2).1 v).trans (e (patch z h is₀ y.1,y.2))
  · intro s v e y
    exact ((pass_restore a sz j z h T coin y.1 y.2).2 v).trans (e (patch z seed₀ is₀ y.1,y.2))


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
