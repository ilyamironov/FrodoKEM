import SynthOperand
import SynthBody
import SynthPorts
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Wire Hardware QuantumSparseStorage.Reversible
open Structural.Control StructPort.Route
open Source.Adaptive.Readout.Packed
open Tick (gates controller controller_cost)
open Tick.Sweep (board wires)
namespace Selector
open Coherent
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable [NeZero u] (w n q k l : ℕ) (le : n ≤ 2*q) (z : Packet p u c)
  (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)
  (a : Phase q) (j : Fin (4*q))
local notation "F" => Coherent.Word (Pins.Code p w u q)
local notation "J" => QROM.Word (rowBits p) × Coherent.Space p w q k l
local notation "W" => board (Packed.rows z) (Physical.emptyEntry p w) n ops fit (pass a) j.val
local notation "R" => Register p (wires p w u c q n)
local notation "f" => Pins.instruction w q k l le z ops (pass a) j.val
local notation "P" => Coherent.Synth.Hardware p w u q k l
local notation "B" => SynthScan.Scratch p (2*(q+q)+2)
local notation "D₀" => Val (addressWidth p) → Bool
local notation "pins" => (fun x : J => Pins.signals w q k l le (Prod.snd x))
local notation "ι" => (fun x : P => (initial p (wires p w u c q n),x))

def loadProgram (g : Program p R) : Unitary (R × P) :=
  Ports.surround (W).src (W).dst pins
    (Assembly.gate (fun _ => Stage.blank p) (Coherent.Synth.dummy p) g)

def readTick (middle : Shared.Circuit p P) : Option (Shared.Circuit p (R × P)) :=
  (fetchPair w n z ops fit a j).map fun gr =>
    .seq (.fixed (loadProgram w n q k l le z ops fit a j gr.1))
      (.seq (middle.reserve R) (.fixed (loadProgram w n q k l le z ops fit a j gr.2)))

theorem reverse_action {L M : Type} [Fintype L] [Fintype M] (v : L → Unitary M) :
    (act v).symm = act fun i => (v i).symm := by
  apply LinearIsometryEquiv.ext
  intro s
  apply (act v).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext ⟨a,b⟩
  change s (a,b) = v a ((v a).symm (WithLp.toLp 2 (fun j => s (a,j)))) b
  rw [LinearIsometryEquiv.apply_symm_apply]

variable [NeZero c] [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
    (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k) (coin : Coins p t)
local notation "mid" => Coherent.Synth.body cx w q k l le coin z ok hk
local notation "spec" => Coherent.Synth.circuit cx w q k l le coin z ok hk f
open Physical.HeaderGate (Along)

/-- Both parsed programs are run, with the same board on each side
of the shared-oracle body. Only the outer selector register is fresh. -/
theorem linked :
    ∃ G, readTick w n q k l le z ops fit a j mid = some G ∧
      (∀ x y, G.charge x y = (spec).charge x y) ∧
      ∀ T : Table p, Along ι ((spec).run T) (G.run T) := by
  obtain ⟨g,r,h,hg,hr⟩ := selector_pair w n q k l le z ops fit a j
    (fun _ => Stage.blank p) (Coherent.Synth.dummy p)
  unfold readTick
  rw [h,Option.map_some]
  refine ⟨_,rfl,?_,?_⟩
  · intro x y
    change y + (((mid).reserve R).charge x y + y) = y + ((mid).charge x y + y)
    rw [Shared.Circuit.reserve_charge]
  · intro T
    have a₁ := Ports.link (p:=p) (C:=B) (D:=D₀) (W).src (W).dst pins (W).apart _ _ hg
    have a₂ := Ports.link (p:=p) (C:=B) (D:=D₀) (W).src (W).dst pins (W).apart _ _ hr
    have b : Along ι ((mid).run T) (((mid).reserve R).run T) := by
      rw [Shared.Circuit.reserve_run]
      intro s t e x
      rw [act_apply]
      exact congrArg (fun v => (mid).run T v x)
        (show WithLp.toLp 2 (fun y => t (ι y)) = s by ext y; exact e y)
    simp only [Coherent.Synth.circuit,Shared.Circuit.run,Coherent.Synth.ready,reverse_action]
    exact a₁.then_gate (b.then_gate a₂)

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
