import FreeScriptPorts
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware dummy)
variable {p : Profile} {R I K : Type} [Fintype R] [Fintype I] [Fintype K]

namespace Indexed
open SynthReader.Selector
open Source.Adaptive.Readout.Packed.Tick.Sweep (board wires)
variable {u c : ℕ}
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable [NeZero u] (w n q k l : ℕ) (le : n ≤ 2*q) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)
    (a : Phase q) (j : Fin (4*q))
local notation "P" => Hardware p w u q k l
local notation "Body" => R × FreeDetect.Port p × P
local notation "J" => QROM.Word (rowBits p) × Coherent.Space p w q k l
local notation "B" => SynthScan.Scratch p (2*(q+q)+2)
local notation "D₀" => Val (addressWidth p) → Bool
local notation "W" => board (Packed.rows z) (Physical.emptyEntry p w) n ops fit (SynthReader.Selector.pass a) j.val
local notation "pins" => (fun x : J => Coherent.Pins.signals w q k l le (Prod.snd x))
local notation "N" => wires p w u c q (2*q)
local notation "code" => Coherent.Pins.instruction w q k l le z ops (SynthReader.Selector.pass a) j.val

include le in
theorem pad (p : Profile) (w u c : ℕ) : wires p w u c q n ≤ wires p w u c q (2*q) :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _

def nop : Program p I := .block (.fixed (LinearIsometryEquiv.refl ℂ _))

def fetch (f : Program p Body) : Option (Program p (Register p N × Body)) :=
  (fetchPair w n z ops fit a j).map fun gr =>
    let stage := fun g => lift R (pad n q le p w u c) (loadProgram w n q k l le z ops fit a j g)
    .seq (.block (.fixed (stage gr.1))) (.seq (f.reserve (Register p N)) (.block (.fixed (stage gr.2))))

theorem fetch_ok (f : Program p Body) :
    let V := Coherent.Synth.ready w q k l code
    Same (Prod.mk (initial p N))
      (.seq (publicPart R (.fixed V)) (.seq f (publicPart R (.fixed V.symm))))
      ((fetch w n q k l le z ops fit a j f).getD nop) := by
  obtain ⟨g,r,h,hg,hr⟩ := selector_pair w n q k l le z ops fit a j
    (fun _ => Stage.blank p) (Coherent.Synth.dummy p)
  have g₁ := SynthReader.Ports.link (p:=p) (C:=B) (D:=D₀) (W).src (W).dst pins (W).apart _ _ hg
  have g₂ := SynthReader.Ports.link (p:=p) (C:=B) (D:=D₀) (W).src (W).dst pins (W).apart _ _ hr
  have left := Same.lifted R (pad n q le p w u c) g₁
  have right := Same.lifted R (pad n q le p w u c) g₂
  simp only [fetch,h,Option.map_some,Option.getD_some,Coherent.Synth.ready,reverse_action]
  exact left.pair ((Same.reserve f (initial p N)).pair right)

end Indexed
end
end Frodo.Security.SeedOnly.UniformGate.Free
