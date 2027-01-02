import JoinParse
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (missing plan formulaGates fields indexedEmit)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
local notation "In" => packetInput p users caps true
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

open AddressWire.Print (meter meter_append meter_fixed)
open Figure5LimitedEncoding (bits)
variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "flat" => Flat.code a sz j z


local notation "reg" => AddressWire.Space p (width a sz j+1)

/-- Every elementary selection instruction and the entire query/slot
    skeleton. The slot unitaries are parameters to the parser. -/
def script {d : ℕ} : Script In d (fun i pkt _ =>
    header ++ AddressWire.Binary.encode (Flat.code a sz i pkt)) :=
  (Script.fixed (input:=In) (d:=d) header).append (Flat.script a sz (d:=d))

def printer := (script a sz (d:=0)).uniform
local notation "m₀" => printer a sz

def clock := 148 + Flat.clock a sz j

def binaryCap := 73 + Flat.binaryCap a sz j

def printSpace := MarkPrint.memory j (packetLength p sz j) (clock a sz j) + binaryCap a sz j

private theorem meter_prefix {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {f : ∀ n, X n → List ℕ → List Bool} (s : Script input 0 f) (i : ℕ)
    (u : List Bool) (hu : u.length = 73) (n : ℕ)
    (h : s.uniform.machine.states + s.uniform.time i = n) :
    let m := ((Script.fixed u).append s).uniform
    m.machine.states + m.time i = 148 + n := by
  change meter ((Script.fixed u).append s) i 0 = 148 + n
  rw [meter_append,meter_fixed,hu]
  exact congrArg (148 + ·) h

theorem clock_exact : (m₀).machine.states + (m₀).time j = clock a sz j :=
  meter_prefix (Flat.script a sz) j header header_length _ (Flat.clock_exact a sz j)

theorem print_poly :
    Poly (m₀).time ∧ Poly (clock a sz) ∧ Poly (binaryCap a sz) ∧ Poly (printSpace a sz) := by
  obtain ⟨_,clk,_,bin,_⟩ := Flat.uniform a sz (Poly.const 0)
  have c := (Poly.const 148).add clk
  have b := (Poly.const 73).add bin
  exact ⟨(m₀).polynomial,c,b,(memory_poly sz p c).add b⟩

private theorem print_space {X : ℕ → Type} {input out : ∀ n, X n → List Bool}
    (m : Uniform input out) (i : ℕ) (x : X i) (r : ℕ)
    (exactClock : m.machine.states + m.time i = r) (k : ℕ) (hk : k ≤ m.time i) :
    (m.machine.run i (input i x) k).space ≤ MarkPrint.memory i (input i x).length r := by
  have states : m.machine.states ≤ r := (Nat.le_add_right _ _).trans exactClock.le
  have steps : m.time i ≤ r := (Nat.le_add_left _ _).trans exactClock.le
  refine (m.space_bound i x le_rfl hk).trans ?_
  unfold Uniform.space UniformCircuit.Machine.space MarkPrint.memory
  gcongr

private theorem output_of {X : ℕ → Type} {input out : ∀ n, X n → List Bool}
    {w : ℕ} {p : Profile} (m : Uniform input out) (i : ℕ) (x : X i)
    (r b : ℕ) (ops : List (AddressWire.Instr p (w+1)))
    (xs : List (Item (AddressWire.Space p (w+1)))) (shape : Item.calls xs = tags)
    (word : out i x = header ++ AddressWire.Binary.encode ops)
    (met : m.machine.states + m.time i = r)
    (bin : (AddressWire.Binary.encode ops).length ≤ b) :
    let sim := m.machine.run i (input i x)
    let raw := (sim (m.time i)).output
    (sim (m.time i)).state = none ∧
    raw = header ++ AddressWire.Binary.encode ops ∧
    parse p w (Item.normalize xs) raw = some (ops,Item.weave (Item.normalize xs) tags) ∧
    (∀ q, Item.eval q (Item.weave (Item.normalize xs) tags) = Item.eval q xs) ∧
    m.machine.states + m.time i = r ∧
    raw.length = 73 + (AddressWire.Binary.encode ops).length ∧
    raw.length ≤ 73 + b ∧
    ∀ k ≤ m.time i, (sim k).space + raw.length ≤
      MarkPrint.memory i (input i x).length r + (73+b) := by
  intro sim raw
  have out' : raw = header ++ AddressWire.Binary.encode ops := (m.generates i x).2.trans word
  have exactlen : raw.length = 73 + (AddressWire.Binary.encode ops).length := by
    rw [out',List.length_append,header_length]
  have cap : raw.length ≤ 73 + b := exactlen.le.trans (Nat.add_le_add_left bin _)
  obtain ⟨eq,agree⟩ := parse_normalize xs shape ops
  refine ⟨(m.generates i x).1,out',by rw [out']; exact eq,agree,met,exactlen,cap,?_⟩
  intro k hk
  exact Nat.add_le_add (print_space m i x r met k hk) cap

/-- The finite machine emits a binary stream independent of the private
    coefficients and shared table. The reservation includes a separate
    copy of the complete output alongside each intermediate configuration. -/
theorem printed (xs : List (Item reg)) (shape : Item.calls xs = tags) :
    let machine := m₀
    let sim := machine.machine.run j (serial true z)
    let raw := (sim (machine.time j)).output
    (sim (machine.time j)).state = none ∧
    raw = header ++ AddressWire.Binary.encode flat ∧
    parse p (width a sz j) (Item.normalize xs) raw =
      some (flat,Item.weave (Item.normalize xs) tags) ∧
    (∀ q, Item.eval q (Item.weave (Item.normalize xs) tags) = Item.eval q xs) ∧
    machine.machine.states + machine.time j = clock a sz j ∧
    raw.length = 73 + (AddressWire.Binary.encode flat).length ∧
    raw.length ≤ binaryCap a sz j ∧
    ∀ k ≤ machine.time j, (sim k).space + raw.length ≤ printSpace a sz j := by
  have bound := output_of m₀ j z _ _ flat xs shape rfl (clock_exact a sz j)
    (Flat.physical a sz j z 0).2.2.1
  have n : (In j z).length = packetLength p sz j := MatrixOracle.serial_exact true z
  rw [n] at bound
  exact bound

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
