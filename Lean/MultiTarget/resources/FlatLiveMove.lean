import FlatHistory
import SpreadReach

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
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
local notation "E" => label a sz j z
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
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

local notation "reg" => AddressWire.Space p (width a sz j+1)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Route.pad a sz j (Detector.link a sz j z (cleanAt v x))
local notation "xs" => code a sz j z

variable (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "V₀" => fun ops => Assembly.gate ht T (AddressWire.run ops)
local notation "V₁" => fun ops => Shared.Circuit.run T (AddressWire.compile coin ops)
local notation "act₀" => Coherent.Synth.update W coin T z

private theorem chain {n : ℕ} (p₀ p₁ p₂ : List (AddressWire.Instr p (n+1)))
    {b c d e : AddressWire.Space p (n+1)}
    (f : Moves (V₀ p₀) b c) (g : Moves (V₀ p₁) c d) (k : Moves (V₀ p₂) d e)
    (f' : Moves (V₁ p₀) b c) (g' : Moves (V₁ p₁) c d) (k' : Moves (V₁ p₂) d e) :
    Moves (V₀ (p₀ ++ p₁ ++ p₂)) b e ∧ Moves (V₁ (p₀ ++ p₁ ++ p₂)) b e := by
  dsimp only
  rw [AddressWire.run_append (p₀ ++ p₁),AddressWire.run_append p₀,
    AddressWire.compile_append coin T (p₀ ++ p₁),AddressWire.compile_append coin T p₀]
  exact ⟨(f.next g).next k,(f'.next g').next k'⟩

/-- Lifting the physical history sweep preserves its action and the
    zero workspace in both executions. -/
theorem write_moves (x y : AddressWire.Space p (placeWidth a sz j+1))
    (step : Moves (V₀ (orderedCode a sz j)) x y) :
    Moves (V₀ (write a sz j)) (Route.pad a sz j x) (Route.pad a sz j y) ∧
    Moves (V₁ (write a sz j)) (Route.pad a sz j x) (Route.pad a sz j y) := by
  have actual : Moves (V₁ (orderedCode a sz j)) x y := by
    dsimp only
    rw [seeded_write]
    exact step
  exact ⟨step.along (lift_logical a sz j _ ht T),actual.along (lift_seeded a sz j _ coin T)⟩

local notation "bank₀" => digest z ht
local notation "ext₀" => (bank₀,clear p,clear p)
local notation "hits" => Coherent.Synth.liveFlags cx W Q k₀ ℓ («d»:=2*Q) le_rfl coin T z
local notation "choice" => Coherent.Synth.chosen coin T z

theorem write_active (v : F) (x : padded)
    (user : Fin U) (ct : Source.Cipher p) (idx : ℕ)
    (hit : dec v = some (.select user ct,idx)) (enc : v = opv (some (.select user ct,idx))) :
    Moves (V₀ (orderedCode a sz j))
      (SelectScan.marked a sz j z T coin v x) (SelectScan.marked a sz j z T coin v (act₀ (dec v) x)) := by
  obtain ⟨hflags,hpick,_⟩ := SelectScan.retain a j z T coin v x
  unfold SelectScan.marked
  rw [hflags,hpick,hit]
  exact Active a sz j z ext₀ (hits v blankRow x)
    (value (cx).encode (choice (some (.select user ct,idx)) x)) v coin T user ct idx x enc rfl

theorem write_inactive (v : F) (x : padded) (off : v (.inl 15) = false) :
    Moves (V₀ (orderedCode a sz j))
      (SelectScan.marked a sz j z T coin v x) (SelectScan.marked a sz j z T coin v x) :=
  Off a sz j z ext₀ (hits v blankRow x)
    (value (cx).encode (choice (dec v) x)) v ht T x off

private theorem move (v : F) (x y : padded)
    (hx : cost₀ x ≤ 2*(Q+Q)+1) (hy : cost₀ y ≤ 2*(Q+Q)+1)
    (step : Moves (V₀ (orderedCode a sz j))
      (SelectScan.marked a sz j z T coin v x) (SelectScan.marked a sz j z T coin v y)) :
    Moves (V₀ xs) (link₀ v x) (link₀ v y) ∧ Moves (V₁ xs) (link₀ v x) (link₀ v y) := by
  obtain ⟨f,_,f',_⟩ := Spread.reach a sz j z T coin v x hx
  obtain ⟨_,k,_,k'⟩ := Spread.reach a sz j z T coin v y hy
  obtain ⟨g,g'⟩ := write_moves a sz j T coin _ _ step
  exact chain T coin (Spread.prepare a sz j z) (write a sz j) (Spread.unprepare a sz j z)
    f g k f' g' k'

/-- A canonical selection transposes exactly the addressed history entry.
    The old entry may be occupied, and the index need not be in range. -/
theorem active (v : F) (x : padded) (hx : cost₀ x ≤ 2*(Q+Q)+1)
    (user : Fin U) (ct : Source.Cipher p) (idx : ℕ)
    (hit : dec v = some (.select user ct,idx)) (enc : v = opv (some (.select user ct,idx))) :
    let y := act₀ (dec v) x
    Moves (V₀ xs) (link₀ v x) (link₀ v y) ∧ Moves (V₁ xs) (link₀ v x) (link₀ v y) :=
  move a sz j z T coin v x _ hx ((SelectScan.retain a j z T coin v x).2.2.le.trans hx)
    (write_active a sz j z T coin v x user ct idx hit enc)

/-- Every pass of the uncomputation also runs on disabled inputs. -/
theorem inactive (v : F) (x : padded) (hx : cost₀ x ≤ 2*(Q+Q)+1)
    (off : v (.inl 15) = false) :
    Moves (V₀ xs) (link₀ v x) (link₀ v x) ∧ Moves (V₁ xs) (link₀ v x) (link₀ v x) :=
  move a sz j z T coin v x x hx hx (write_inactive a sz j z T coin v x off)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
