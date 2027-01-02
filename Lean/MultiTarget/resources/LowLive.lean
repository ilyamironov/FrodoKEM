import LowLiveMove

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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
set_option pp.maxSteps 480
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Mark.Route.Flat (Correct CleanPair executes_at executes_of_clean disabled_of_moves)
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
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool

open Control.Structural Physical
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "padded" => Label p W (2*Q)
local notation "tab" => Wide.Common.layout cx W Q S ℓ («d»:=2*Q) le_rfl
local notation "blankRow" => (fun _ : Fin (rowBits p) => false)
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl

local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Route.pad a sz j (Detector.link a sz j z (cleanAt v x))
local notation "xs" => Route.lift a sz j (selection a sz j z)

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "V₀" => Assembly.gate ht T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)
local notation "act₀" => Coherent.Synth.update W coin T z

/-- The same printed list restores any enabled clean column, including
    one whose addressed record was already occupied. -/
theorem reversing :
    CleanPair a sz j z ht T V₀ ∧ CleanPair a sz j z ht T V₁ := by
  have both (v : F) (x : padded) (hx : cost₀ x ≤ 2*(Q+Q)+1)
      (user : Fin U) (ct : Source.Cipher p) (idx : ℕ) (hit : dec v = some (.select user ct,idx))
      (enc : v = opv (some (.select user ct,idx))) :
      let y := SelectScan.effect W ht T z (dec v) x
      (Moves V₀ (link₀ v x) (link₀ v y) ∧ Moves V₁ (link₀ v x) (link₀ v y)) ∧
      (Moves V₀ (link₀ v y) (link₀ v x) ∧ Moves V₁ (link₀ v y) (link₀ v x)) := by
    intro y
    have hy : cost₀ y ≤ 2*(Q+Q)+1 := by
      dsimp only [y]
      rw [SelectScan.to_update,Coherent.Synth.update_cost]
      exact hx
    have f := active a sz j z T coin v x hx user ct idx hit enc
    have b := active a sz j z T coin v y hy user ct idx hit enc
    dsimp only at f b
    rw [← SelectScan.to_update] at f b
    dsimp only [y] at b
    rw [SelectScan.twice] at b
    exact ⟨f,b⟩
  constructor
  · intro v x hx user ct idx hit enc
    have r := both v x hx user ct idx hit enc
    exact ⟨r.1.1,r.2.1⟩
  · intro v x hx user ct idx hit enc
    have r := both v x hx user ct idx hit enc
    exact ⟨r.1.2,r.2.2⟩

theorem clean_ideal :
    CleanPair a sz j z h T (Assembly.gate h T (AddressWire.run xs)) := by
  obtain ⟨t',c,rfl,_⟩ := PrivateCoins.realizes_all h
  exact (reversing a sz j z T c).1

theorem clean_seeded :
    CleanPair a sz j z ht T V₁ := (reversing a sz j z T coin).2

theorem ideal_correct :
    Route.Flat.Correct a sz j z h T (Assembly.gate h T (AddressWire.run xs)) := by
  refine ⟨executes_of_clean a sz j z h T _ (clean_ideal a sz j z h T),?_⟩
  obtain ⟨t',c,rfl,_⟩ := PrivateCoins.realizes_all h
  exact disabled_of_moves a sz j z _ T _
    (fun v x hx off => (inactive a sz j z T c v x hx off).1)

theorem seeded_correct : Route.Flat.Correct a sz j z ht T V₁ :=
  ⟨executes_at a sz j z T coin _ (clean_seeded a sz j z T coin),
   disabled_of_moves a sz j z ht T _ (fun v x hx off => (inactive a sz j z T coin v x hx off).2)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
