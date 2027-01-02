import LowDispatch
import LowCells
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

/-- A disabled block fixes each bounded canonical label. It may use
other labels internally. The addresses and complete output must agree. -/
def Fixed (V : Unitary reg) (o : O) : Prop :=
  dec (opv o) = o → ∀ x : padded, cost₀ x ≤ B → Moves V (pt o x) (pt o x)

/-- A component obligation refers to a single decoded operation family. -/
structure Implements (r : Kind) (V : Unitary reg) : Prop where
  active : ∀ o : O, kind o = some r → Cell a sz j z h T V o
  disabled : ∀ o : O, kind o ≠ some r → Fixed a sz j z V o

def Covers (rs : List Kind) (V : Unitary reg) : Prop :=
  ∀ o : O, (∀ r ∈ rs, kind o ≠ some r) → Fixed a sz j z V o

structure Handles (rs : List Kind) (V : Unitary reg) : Prop where
  active : ∀ r ∈ rs, ∀ o : O, kind o = some r → Cell a sz j z h T V o
  disabled : Covers a sz j z rs V

variable {A D : Unitary (AddressWire.Space p (placeWidth a sz j+1))} {o : Pulse.Output p (widths j) (users j)}

/-- Prefix identity uses the input column of an inactive operation. -/
theorem cell_before (blank : Fixed a sz j z A o) (main : Cell a sz j z h T D o) :
    Cell a sz j z h T (A.trans D) o := by
  intro ok x hx y hy
  have e : A (Loader.vector (pt o x)) = Loader.vector (pt o x) := (blank ok x hx).column
  change D (A (Loader.vector (pt o x))) (pt o y) = _
  rw [e]
  exact main ok x hx y hy

/-- Using the output row here avoids any assumption about intermediate
occupancy, even for a coherent sparse-database update. -/
theorem cell_after (main : Cell a sz j z h T A o) (blank : Fixed a sz j z D o) :
    Cell a sz j z h T (A.trans D) o :=
  fun ok x hx y hy => (blank ok y hy _).trans (main ok x hx y hy)

theorem cons {r : Kind} {rs : List Kind} (fresh : r ∉ rs)
    (first : Implements a sz j z h T r A) (tail : Handles a sz j z h T rs D) :
    Handles a sz j z h T (r::rs) (A.trans D) := by
  constructor
  · intro s hs o k
    rcases List.mem_cons.mp hs with eq|mem
    · subst s
      apply cell_after a sz j z h T (first.active o k)
      apply tail.disabled o
      intro t ht h'
      exact fresh ((Option.some.inj (h'.symm.trans k)) ▸ ht)
    · apply cell_before a sz j z h T _ (tail.active _ mem o k)
      apply first.disabled
      intro h'
      exact fresh ((Option.some.inj (k.symm.trans h')) ▸ mem)
  · intro o miss ok x hx
    exact (first.disabled o (miss _ List.mem_cons_self) ok x hx).next
      (tail.disabled o (fun t ht => miss t (List.mem_cons_of_mem _ ht)) ok x hx)

theorem idle_of_none {p : Profile} {w u : ℕ} (o : Pulse.Output p w u) (ho : kind o = none) : Idle o := by
  rcases o with _|⟨c,_⟩
  · trivial
  cases c <;> simp [kind,Idle] at *

theorem cells_of_handles (all : Handles a sz j z h T schedule A) :
    Cells a sz j z h T A := by
  intro o
  cases e : kind o with
  | some r => exact all.active r (complete r) o e
  | none =>
    have off := all.disabled o (fun r _ eq => by rw [e] at eq; contradiction)
    intro ok x hx y hy
    exact (off ok y hy _).trans (idle a sz j z h T o (idle_of_none o e) ok x hx y hy)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
