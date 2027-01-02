import MonitorBoardSlot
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
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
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
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Machine.Select
open AddressWire.Install (Moves)
open PublicGen (ofFamily Expr)
open PublicGen.Traces (transfer_frame transfer_src transfer_dst wire_val)
open Hardware
open Control.Structural (Pass)
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "d" => placeWidth a sz j
local notation "X" => ofFamily a sz
local notation "H" => 2*Q*Physical.entryWidth p W
local notation "Y" => Packed.Tick.payloadWidth p W U (4*Q)
local notation "L" => Routing.left.eval X j
local notation "D" => PublicGen.Expr.eval X (Routing.right p) j
local notation "src₀" => PublicGen.Expr.eval X (Routing.history p) j
local notation "wire₀" => Machine.wire a sz j
local notation "at₀" => PublicGen.Traces.wire d
local notation "word₀" => Detector.word a sz j z
local notation "cnot" => Routing.copyBits a sz j
local notation "swap₀" => Routing.swapBits a sz j
local notation "replace₀" => Detector.pinsSet a j (caps:=caps)
local notation "code₀" => a.code j (Wire.PublicData.keys (Prod.fst z))
local notation "fit₀" => a.uniform.length j (Wire.PublicData.keys (Prod.fst z))

local notation "ambient" => AddressWire.Space p (d+1)
local notation "load₀" => mounted a sz j z
local notation "reg₀" => localReg a sz j z
local notation "link₀" => Detector.link a sz j z

open UniformCircuit.Routine.Streaming (atReg)
open AddressWire (Instr)
variable (r : List ℕ) (h : Tape p) (T : Table p)
local notation "phase₀" => PublicGen.Selector.phaseAt r
local notation "index₀" => atReg 0 r
local notation "f₀" => Coherent.Pins.instruction W Q k₀ ℓ le_rfl z code₀ phase₀ index₀
local notation "update₀" => updated a j z phase₀ index₀
local notation "ready₀" => Coherent.Synth.ready W Q k₀ ℓ f₀
local notation "slot₀" => slot a sz j z

def routed (back : Bool) : List (Instr p (d+1)) :=
  Routing.enter a sz j ++ Machine.selector a sz back j z r ++ Routing.leave a sz j

theorem enter (x : P) :
    Moves (Assembly.gate h T (AddressWire.run (Routing.enter a sz j))) (link₀ x) (slot₀ x) := by
  intro ψ
  rw [slot,Routing.enter_at,mounted,Equiv.symm_apply_apply]; rfl

theorem leave (x : P) :
    Moves (Assembly.gate h T (AddressWire.run (Routing.leave a sz j))) (slot₀ x) (link₀ x) := by
  intro ψ
  change Assembly.gate h T (AddressWire.run (Routing.leave a sz j))
    ψ (AddressWire.empty p,(initial p 0).1,word₀ x) = _
  rw [Routing.leave_at]; rfl

private theorem circuit (back : Bool) :
    Assembly.gate h T (AddressWire.run (routed a sz j z r back)) =
    ((Assembly.gate h T (AddressWire.run (Routing.enter a sz j))).trans
      (Assembly.gate h T (AddressWire.run (Machine.selector a sz back j z r)))).trans
      (Assembly.gate h T (AddressWire.run (Routing.leave a sz j))) := by
  unfold routed
  erw [AddressWire.run_append,AddressWire.run_append]

private theorem ready_at (x : P) : Moves ready₀ (update₀ x) x := fun _ => rfl

theorem perform (x : P) :
    Moves (Assembly.gate h T (AddressWire.run (routed a sz j z r false)))
      (link₀ x) (link₀ (update₀ x)) ∧
    Moves (Assembly.gate h T (AddressWire.run (routed a sz j z r true)))
      (link₀ (update₀ x)) (link₀ x) := by
  obtain ⟨a₁,a₂⟩ := moves a sz j z phase₀ index₀ h T x
  rw [circuit,circuit]
  simp only [Machine.selector, Bool.false_eq_true, ↓reduceIte]
  exact ⟨((enter a sz j z h T x).next a₁).next (leave a sz j z h T (update₀ x)),
    ((enter a sz j z h T (update₀ x)).next a₂).next (leave a sz j z h T x)⟩

/-- The two edited selectors implement the entire ready operation and
its inverse on the coherent hardware. No live-source restriction, valid
history, or cleanliness of the payload is needed. -/
theorem along :
    Along link₀ ready₀ (Assembly.gate h T (AddressWire.run (routed a sz j z r false))) ∧
    Along link₀ (ready₀).symm (Assembly.gate h T (AddressWire.run (routed a sz j z r true))) := by
  constructor
  · intro s t eq x
    have act := (perform a sz j z r h T (update₀ x)).1 t
    rw [involutive] at act
    exact act.trans ((eq (update₀ x)).trans (ready_at a j z r x s).symm)
  · intro s t eq x
    have hback := ready_at a j z r (update₀ x)
    rw [involutive] at hback
    exact ((perform a sz j z r h T x).2 t).trans
      ((eq (update₀ x)).trans (hback.reverse s).symm)

variable {t : ℕ} (coin : Coins p t)
local notation "h₀" => PrivateCoins.eval coin

theorem seeded (back : Bool) :
    (AddressWire.compile coin (routed a sz j z r back)).run T =
    Assembly.gate h₀ T (AddressWire.run (routed a sz j z r back)) := by
  have start : (AddressWire.compile coin (Routing.enter a sz j)).run T =
      Assembly.gate h₀ T (AddressWire.run (Routing.enter a sz j)) := by
    ext ψ ⟨m,b,v⟩
    rw [Routing.enter_physical,Routing.enter_at]
  have stop : (AddressWire.compile coin (Routing.leave a sz j)).run T =
      Assembly.gate h₀ T (AddressWire.run (Routing.leave a sz j)) := by
    ext ψ ⟨m,b,v⟩
    rw [Routing.leave_physical,Routing.leave_at]
  have rel (xs : List (Op p N)) :
      (AddressWire.compile coin (AddressWire.Install.code wire₀ (xs.map Instr.legacy))).run T =
        Assembly.gate h₀ T (AddressWire.run
          (AddressWire.Install.code wire₀ (xs.map Instr.legacy))) := by
    have map_eq : AddressWire.Install.code wire₀ (xs.map Instr.legacy) =
        (UniformGate.Placement.lift wire₀ xs).map Instr.legacy := by
      simp [AddressWire.Install.code,UniformGate.Placement.lift,
        Function.comp_def,AddressWire.Install.instr]
    rw [map_eq,AddressWire.compiled_legacy,AddressWire.legacy_run] <;> rfl
  rw [circuit,routed]
  erw [AddressWire.compile_append,AddressWire.compile_append,start,stop,Machine.selector]
  rw [rel]

theorem seeded_along :
    Along link₀ ready₀ ((AddressWire.compile coin (routed a sz j z r false)).run T) ∧
    Along link₀ (ready₀).symm ((AddressWire.compile coin (routed a sz j z r true)).run T) := by
  rw [seeded,seeded]
  exact along a sz j z r h₀ T

end Compact.Machine.Select
end
end Frodo.Security.SeedOnly.UniformGate.Free
