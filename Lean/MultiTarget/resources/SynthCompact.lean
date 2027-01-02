import SynthAccounting
import SynthColumns

/-! Instantiate the monitor at the direct bit order, the source's actual
history height and the concrete register size. The unitary-node account
and the selected primitive costs are deliberately reported separately. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users widths : ℕ → ℕ} (a : Source.Family p users widths)
    (j : ℕ) [NeZero (users j)] (cap : ℕ) [NeZero cap]
    {t : ℕ} (coin : Coins p t) (T : Table p)
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
open QuantumChallengeCell
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "K" => SynthField.need p W
local notation "L" => WideRead.Board.reserve p W U cap Q
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p

theorem compact (base : Ietf.Primitives) (data : Wire.PublicData p U cap)
    (mode : Public.Mode) (r x y : ℕ) :
    let pkt := (data,MatrixOracle.registered (ofBase p base) data.keys)
    let run := Routed.Joint.programs a j cap pkt (fun _ => Stage.blank p) (dummy p)
    let h := run.height
    let code := Source.Adaptive.Readout.output a j data.keys
    let size := Source.Adaptive.Readout.output_le a j data.keys
    let m := monitorAt cx ok a j cap pkt coin K le_rfl
    Shared.Monitor.output m T mode = publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode ∧
    (Shared.Monitor.execute m r).queries = Account.visits Q r * (16*Q+10) ∧
    (Shared.Monitor.execute m r).charge x y ≤ tariff p W Q r x y ∧
    Storage.bits (Assembly.Joint (Q+Q)
      (Register p (Packed.Tick.Sweep.wires p W U cap Q h) × Hardware p W U Q K L)) ≤
        space p W U cap Q K t ∧
    SynthReader.Bill.live W h K pkt code size t ≤ SynthReader.Bill.space p W U cap Q h K t ∧
    ∀ (inputs : Fin (Account.visits Q r) → Account.Input p W U Q K L)
      (addr : Fin (2*r+1) → Fin (SynthReader.Detector.count Q) → Fin 4 → Fin (PackedDetector.A p) → Bool)
      (buf : Fin (2*r+1) → Fin (SynthReader.Detector.count Q) → Fin 4 → Fin (PackedDetector.F p) → Bool),
      SynthReader.Bill.amplified W h K pkt code size coin r addr buf * y +
        (∑ i, Account.step cx ok W Q K L run.fits coin T pkt le_rfl x y (inputs i)) ≤
        Account.time p W U cap Q h K t r x y := by
  intro pkt run h code size m
  obtain ⟨law,count,price,room,readers⟩ :=
    verified cx ok a j cap coin T K le_rfl base data mode r x y
  exact ⟨law,count.trans (Account.calls Q r).symm,price,room,readers.1,
    Account.bounded cx ok W Q K L run.fits coin T pkt le_rfl h code size r x y⟩

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
