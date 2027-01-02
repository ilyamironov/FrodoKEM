import LowRow
import LowFeed

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Scan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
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
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth

local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs
local notation "E" => SelectScan.packed a sz j z
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "bankLabel" => fun (b : Bank p U) (x : P) => E (clear p,b,x)
local notation "flags₀" => SelectScan.flags a j z

attribute [local irreducible] AddressWire.Bridge.exchange

/-- With an idle expansion port, the only observable change is the
XOR of the hit mask into the old flags. The answer and stack are
arbitrary. The same sequence of gates undoes a complete traversal. -/
theorem gather_effect (b : Bank p U) (T : Table p)
    {V : Unitary reg} (hv : Along (bankLabel b)
      ((SynthScan.gather (a:=addressWidth p) src (flags₀ b) (List.finRange M)).run T) V)
    (answer : Val (addressWidth p) → Bool) (x : Y) (old : Bits M) :
    let state := fun bits => bankLabel b ((SynthScan.idle p,bits),answer,x)
    let new := QROM.wordXor old (SynthScan.hit src (flags₀ b) T x)
    Moves V (state old) (state new) ∧ Moves V (state new) (state old) := by
  intro state new
  let hits := SynthScan.hit src (flags₀ b) T x
  have move (bits : Bits M) : Moves V (state (QROM.wordXor bits hits)) (state bits) := by
    apply Moves.along _ hv
    intro ψ
    rw [SynthScan.gather_apply _ _ T ψ answer x bits _ (List.nodup_finRange M)]
    simp only [List.mem_finRange,ite_true,hits]
  have eq : QROM.wordXor new hits = old := QROM.wordXor_cancel old hits
  exact ⟨eq ▸ move new,move old⟩

variable (h : Tape p) (T : Table p)

theorem scanOps_logical : ScanOps a sz j z h T AddressWire.run where
  ask b := SelectScan.shared_row a sz j z h T _ (SelectScan.ideal_ports a sz j z h T) b
  toggle i x := Low.logical a sz j z i h T x
  seed i x := Seed.logical a sz j z i h T x
  append xs ys := AddressWire.run_append xs ys h T
  empty := rfl

theorem scanOps_seeded {t : ℕ} (coin : Coins p t) :
    ScanOps a sz j z (PrivateCoins.eval coin) T (AddressWire.seeded coin) where
  ask b := SelectScan.shared_row a sz j z _ T _ (SelectScan.seeded_ports a sz j z T coin) b
  toggle i x := Low.seeded a sz j z i T coin x
  seed i x := by
    change Moves ((AddressWire.compile coin (Seed.code a sz j i)).run T) _ _
    rw [Route.elementary_seeded _ (Seed.elementary a sz j i)]
    exact Seed.logical a sz j z i _ T x
  append xs ys := AddressWire.compile_append coin T xs ys
  empty := rfl

variable {t : ℕ} (coin : Coins p t)
local notation "V₀" => fun xs => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => fun xs => Shared.Circuit.run T (AddressWire.compile coin xs)

/-- The flat row implements the same check in both interpretations. -/
theorem row_correct (i : Fin M) (b : Bank p U) :
    let spec := (SynthScan.check (a:=addressWidth p) (fun s => src s i)
      (fun s => flags₀ b s i) i).run T
    let ops := row a sz j z i
    Along (bankLabel b) spec (V₀ ops) ∧ Along (bankLabel b) spec (V₁ ops) :=
  ⟨row_along a sz j z h T _ (scanOps_logical a sz j z h T) i b,
   row_along a sz j z _ T _ (scanOps_seeded a sz j z T coin) i b⟩

/-- All rows use the same packed board. No typed operation remains in
the physical instruction list. -/
theorem gather_correct (b : Bank p U) :
    let spec := (SynthScan.gather (a:=addressWidth p) src (flags₀ b) (List.finRange M)).run T
    let ops := gather a sz j z
    Along (bankLabel b) spec (V₀ ops) ∧ Along (bankLabel b) spec (V₁ ops) :=
  ⟨rows_along a sz j z h T _ (scanOps_logical a sz j z h T) _ b,
   rows_along a sz j z _ T _ (scanOps_seeded a sz j z T coin) _ b⟩

theorem gather_clean (b : Bank p U) (answer : Val (addressWidth p) → Bool) (x : Y) (old : Bits M) :
    let state := fun bits => bankLabel b ((SynthScan.idle p,bits),answer,x)
    let new := QROM.wordXor old (SynthScan.hit src (flags₀ b) T x)
    let ops := gather a sz j z
    (Moves (V₀ ops) (state old) (state new) ∧ Moves (V₀ ops) (state new) (state old)) ∧
    (Moves (V₁ ops) (state old) (state new) ∧ Moves (V₁ ops) (state new) (state old)) := by
  obtain ⟨log,real⟩ := gather_correct a sz j z h T coin b
  exact ⟨gather_effect a sz j z b T log answer x old,gather_effect a sz j z b T real answer x old⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Scan
