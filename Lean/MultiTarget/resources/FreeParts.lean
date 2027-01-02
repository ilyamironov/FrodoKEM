import FreePrimitive
import SynthAccounting
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p

open Primitive (depth)

/-- The supplied directory, parsed selectors, and selected local traces
are costed at the public capacity and the actual sampling depth. -/
theorem components (r x y : ℕ) (coin : Coins p (depth U Q r)) (T : Table p) :
    let code := Source.Adaptive.Readout.output a j z.1.keys
    let size := Source.Adaptive.Readout.output_le a j z.1.keys
    SynthReader.Bill.live W (2*Q) k₀ z code size (depth U Q r) ≤
      SynthReader.Bill.space p W U cap Q (2*Q) k₀ (depth U Q r) ∧
    ∀ (inputs : Fin (Coherent.Synth.Account.visits Q r) → Coherent.Synth.Account.Input p W U Q k₀ ℓ)
      (addr : Fin (2*r+1) → Fin (SynthReader.Detector.count Q) → Fin 4 → Fin (PackedDetector.A p) → Bool)
      (buf : Fin (2*r+1) → Fin (SynthReader.Detector.count Q) → Fin 4 → Fin (PackedDetector.F p) → Bool),
      SynthReader.Bill.amplified W (2*Q) k₀ z code size coin r addr buf * y +
        (∑ i, Coherent.Synth.Account.step cx ok W Q k₀ ℓ le_rfl coin T z le_rfl x y (inputs i)) ≤
        Coherent.Synth.Account.time p W U cap Q (2*Q) k₀ (depth U Q r) r x y := by
  intro code size
  exact ⟨SynthReader.Bill.live_le W (2*Q) k₀ z code size _,
    Coherent.Synth.Account.bounded cx ok W Q k₀ ℓ le_rfl coin T z le_rfl (2*Q) code size r x y⟩

section
variable {π : ℕ → Profile} {w u c q s x y : ℕ → ℕ} [∀ i, NeZero (u i)]
theorem components_poly (hw : Poly w) (hu : Poly u) (hc : Poly c) (hq : Poly q)
    (hs : Poly s) (hx : Poly x) (hy : Poly y)
    (hn : Poly fun i => (π i).n) (hd : Poly fun i => (π i).d)
    (hb : Poly fun i => 8*(π i).seedSEBytes) (hf : Poly fun i => 8*(π i).secBytes)
    (hz : Poly fun i => 8*(π i).saltBytes) :
    (Poly fun i => Coherent.Synth.Account.time (π i) (w i) (u i) (c i) (q i) (2*q i)
      (SynthField.need (π i) (w i)) (depth (u i) (q i) (s i)) (s i) (x i) (y i)) ∧
    (Poly fun i => SynthReader.Bill.space (π i) (w i) (u i) (c i) (q i) (2*q i)
      (SynthField.need (π i) (w i)) (depth (u i) (q i) (s i))) := by
  have ht := Primitive.depth_poly hu hq hs
  have le (i : ℕ) : 2*q i ≤ 2*q i := le_rfl
  exact ⟨Coherent.Synth.Account.polynomial le hw hu hc hq ht hs hx hy hn hd hb hf hz,
    (Coherent.Synth.Read.polynomial le hw hu hc hq ht hs hx hy hn hd hb hf hz).2.2.2.2.1⟩
end
end
end Frodo.Security.SeedOnly.UniformGate.Free
