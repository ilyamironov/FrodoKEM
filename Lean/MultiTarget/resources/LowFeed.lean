import LowFeedCode
import FeedCorrect
import FeedPrint

/-! The shift acts on every packed column and preserves the selector
scratch. Repeating the same circuit reverses it, also after seeding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Seed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open Mark.Route
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]

section
variable (j : ℕ) (z : Packet p (users j) (caps j))
    (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "board" => Port p × Bank p U × P
local notation "E" => SelectScan.packed a sz j z
local notation "next₀" => Feed.step a j (caps:=caps) i
local notation "xs" => code a sz j i
attribute [local irreducible] placeWidth

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)

theorem logical (x : board) : Moves V₀ (E x) (E (next₀ x)) :=
  Feed.bundle_moves (good a sz j i) h T _ _
    (Low.scratch_read a sz j z x _) (Low.scratch_read a sz j z x _) rfl rfl
    (Feed.unchanged a sz j z i x) (Feed.dst_change a sz j z i x)

theorem seeded (x : board) : Moves V₁ (E x) (E (next₀ x)) := by
  rw [elementary_seeded _ (elementary a sz j i)]
  exact logical a sz j z i _ T x

theorem restore (x : board) :
    Moves V₀ (E (next₀ x)) (E x) ∧ Moves V₁ (E (next₀ x)) (E x) := by
  have l := logical a sz j z i h T (next₀ x)
  have s := seeded a sz j z i T coin (next₀ x)
  rw [Feed.step_inv a j (caps:=caps) i x] at l s
  exact ⟨l,s⟩

theorem along :
    Along E (Feed.semantic a j (caps:=caps) i) V₀ ∧
    Along E (Feed.semantic a j (caps:=caps) i) V₁ := by
  constructor
  · intro s t eq x
    exact ((restore a sz j z i h T coin x).1 t).trans (eq (next₀ x))
  · intro s t eq x
    exact ((restore a sz j z i h T coin x).2 t).trans (eq (next₀ x))
end

open UniformCircuit.Routine.Streaming
open private Route.num Route.scan from RouteNumbers
local notation "In" => packetInput p users caps true

def script {d : ℕ}
    {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter In d (fun j z r => (i j z r).val)) :
    Script In d (fun j z r => AddressWire.Binary.encode (code a sz j (i j z r))) :=
  let start := Route.num a sz (d:=d) Route.scan
  Feed.bundlePrint (p:=p) (w:=placeWidth a sz) (m:=8*p.seedSEBytes)
    (b:=fun j _ _ => Feed.tag a sz j)
    (o:=fun j z r => present a sz j (i j z r))
    (v:=fun j z r => valid a sz j (i j z r))
    (f:=fun j _ _ => temp a sz j 0) (g:=fun j _ _ => temp a sz j 1)
    (s:=fun j z r => sourceBit a sz j (i j z r))
    (t:=fun j _ _ => Feed.dst a sz j)
    (start.add (Counter.const 0))
    (slotNumber a sz slot (.inl ()))
    (slotNumber a sz slot (.inr (.inr (.inl ()))))
    (Counter.const (portWidth p + 0)) (Counter.const (portWidth p + 1))
    (fun k => slotNumber a sz slot (.inr (.inr (.inr (BitSparse.Packed.reverseBytes _ k)))))
    (fun k => start.add (Counter.const (1+(8*p.seedSEBytes+k.val))))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Seed
