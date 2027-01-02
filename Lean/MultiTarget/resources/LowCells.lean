import OpcodeLiveCells
import RouteLift

/-! The local instruction contract on the original register. Padding is only
introduced when instantiating the existing live-column transport theorem. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open Mark.Route (pool)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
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
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool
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

def Cell (V : Unitary reg) (o : O) : Prop :=
  dec (opv o) = o → ∀ x : padded, cost₀ x ≤ B → ∀ y : padded, cost₀ y ≤ B →
    V (Loader.vector (pt o x)) (pt o y) =
      op (Coherent.Synth.skip o) (EuclideanSpace.single x 1) y

def Cells (V : Unitary reg) : Prop := ∀ o : O, Cell a sz j z h T V o

theorem cells_along {V : Unitary reg} {U' : Unitary (AddressWire.Space p (Route.width a sz j+1))}
    (along : Along (Route.pad a sz j) V U') (cell : Cells a sz j z h T V) :
    Route.OpcodeLive.Cells a sz j z h T U' := by
  have inj : Function.Injective (Route.pad a sz j) := by
    rw [Route.pad_eq]
    exact AddressWire.Install.injective _ _
  intro o valid x hx y hy
  have agree : ∀ r, Loader.vector (Route.pad a sz j (pt o x)) (Route.pad a sz j r) =
      Loader.vector (pt o x) r := by
    intro r
    simp [Loader.vector,inj.eq_iff]
  exact (along _ _ agree (pt o y)).trans (cell o valid x hx y hy)

theorem cells_ideal (xs : List (AddressWire.Instr p (placeWidth a sz j+1)))
    (cell : Cells a sz j z h T (Assembly.gate h T (AddressWire.run xs))) :
    Route.OpcodeLive.Cells a sz j z h T (Assembly.gate h T (AddressWire.run (Route.lift a sz j xs))) :=
  cells_along a sz j z h T (Route.lift_logical a sz j xs h T) cell

theorem cells_seeded {t : ℕ} (coin : Coins p t)
    (xs : List (AddressWire.Instr p (placeWidth a sz j+1)))
    (cell : Cells a sz j z (PrivateCoins.eval coin) T ((AddressWire.compile coin xs).run T)) :
    Route.OpcodeLive.Cells a sz j z (PrivateCoins.eval coin) T
      ((AddressWire.compile coin (Route.lift a sz j xs)).run T) :=
  cells_along a sz j z _ T (Route.lift_seeded a sz j xs coin T) cell

theorem idle_of_eq (o : O) (eq : op (Coherent.Synth.skip o) = LinearIsometryEquiv.refl ℂ _) :
    Cell a sz j z h T (LinearIsometryEquiv.refl ℂ _) o := by
  intro _ x hx y hy
  have iff : pt o y = pt o x ↔ y = x :=
    ⟨fun e => Route.OpcodeLive.faithful a sz j z o y x (by omega) (by omega)
      (congrArg (Route.pad a sz j) e), congrArg (pt o)⟩
  rw [eq]
  change Loader.vector (pt o x) (pt o y) = EuclideanSpace.single x (1:ℂ) y
  simp [Loader.vector,iff]

/-- Selection is performed before this part of the instruction. -/
def Idle {w u : ℕ} : Pulse.Output p w u → Prop
  | none | some (.select ..,_) | some (.launch,_) | some (.requestPre,_) |
    some (.lanePre,_) => True
  | _ => False

theorem idle (o : O) (ho : Idle o) :
    Cell a sz j z h T (LinearIsometryEquiv.refl ℂ _) o := by
  apply idle_of_eq
  rcases o with _|⟨c,k⟩
  · rfl
  cases c with
  | select => rfl
  | launch | requestPre | lanePre =>
    simp only [Coherent.Synth.skip,Coherent.output,Pulse.meaning,Pulse.Code.meaning,Pulse.Result.eval]
    apply Wide.Common.Direct.work_idle
    apply LinearIsometryEquiv.ext
    intro ψ
    ext i
    rfl
  | _ => contradiction

theorem idle_ideal (o : O) (ho : Idle o) :
    Cell a sz j z h T (Assembly.gate h T (AddressWire.run [])) o :=
  idle a sz j z h T o ho

theorem idle_seeded {t : ℕ} (coin : Coins p t) (o : O) (ho : Idle o) :
    Cell a sz j z (PrivateCoins.eval coin) T ((AddressWire.compile coin []).run T) o :=
  idle a sz j z _ T o ho

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
