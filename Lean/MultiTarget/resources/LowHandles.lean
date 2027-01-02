import LowGuard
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
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p

open Control.Structural Physical
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "padded" => Label p W (2*Q)
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ («d»:=2*Q) le_rfl
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "link₀" => fun v x => Detector.link a sz j z (cleanAt v x)

variable (h : Tape p) (T : Table p)
local notation "v₀" => Stage.context z h T
local notation "g₀" => Prod.fst (Wire.splitTape p h)
local notation "b₀" => Stage.blank p
local notation "op" => Coherent.output (w:=W) v₀ T g₀ b₀ (2*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o => link₀ (opv o)
local notation "B" => 2*(Q+Q)+1

variable (piece : Kind → Engine a sz)

theorem sequence_handles (eval : Engine a sz → Unitary reg)
    (nil : eval (identityEngine a sz) = LinearIsometryEquiv.refl ℂ _)
    (app : ∀ l r, eval (Route.Completion.assemble a sz l r) = (eval l).trans (eval r))
    (ok : ∀ r, Implements a sz j z h T r (eval (piece r)))
    (rs : List Kind) (nd : rs.Nodup) :
    Handles a sz j z h T rs (eval (sequence a sz piece rs)) := by
  induction rs with
  | nil =>
    rw [sequence,nil]
    exact ⟨fun _ h' => False.elim (List.not_mem_nil h'),fun _ _ _ _ _ _ => rfl⟩
  | cons r rs ih =>
    rw [sequence,app]
    exact cons a sz j z h T (List.nodup_cons.mp nd).1 (ok r)
      (ih (List.nodup_cons.mp nd).2)

local notation "full" => Engine.code (sequence a sz piece schedule) j z

theorem schedule_ideal (ok : ∀ r, Implements a sz j z h T r
    (Assembly.gate h T (AddressWire.run ((piece r).code j z)))) :
    Cells a sz j z h T (Assembly.gate h T (AddressWire.run full)) :=
  cells_of_handles a sz j z h T (sequence_handles a sz j z h T piece
    (fun e => Assembly.gate h T (AddressWire.run (e.code j z))) rfl
    (fun l r => AddressWire.run_append (l.code j z) (r.code j z) h T) ok schedule once)

theorem schedule_seeded {t : ℕ} (c : Coins p t)
    (ok : ∀ r, Implements a sz j z (PrivateCoins.eval c) T r
      ((AddressWire.compile c ((piece r).code j z)).run T)) :
    Cells a sz j z (PrivateCoins.eval c) T ((AddressWire.compile c full).run T) :=
  cells_of_handles a sz j z _ T (sequence_handles a sz j z _ T piece
    (fun e => (AddressWire.compile c (e.code j z)).run T) rfl
    (fun l r => AddressWire.compile_append c T (l.code j z) (r.code j z)) ok schedule once)

structure Verified (r : Kind) (e : Engine a sz) : Prop where
  ideal : ∀ i packet h' T', Implements a sz i packet h' T' r
    (Assembly.gate h' T' (AddressWire.run (e.code i packet)))
  physical : ∀ i packet {t} (c : Coins p t) T', Implements a sz i packet
    (PrivateCoins.eval c) T' r ((AddressWire.compile c (e.code i packet)).run T')

/-- The same public gate stream works on coherent instruction words in
both interpretations. The only hypotheses here are local to each block. -/
theorem executesBody (ok : ∀ r, Verified a sz r (piece r)) :
    Machine.ExecutesBody a sz (assemble a sz piece) := by
  apply executes_of_cells a sz piece
  · intro i packet h' T'
    exact cells_ideal a sz i packet h' T' _
      (schedule_ideal a sz i packet h' T' piece (fun r => (ok r).ideal i packet h' T'))
  · intro i packet t c T'
    exact cells_seeded a sz i packet T' c _
      (schedule_seeded a sz i packet T' piece c (fun r => (ok r).physical i packet c T'))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
