import ReaderLayersIndexed
import DirectEventCompose

/-! Link the numerical layer layout to the dependent nested sum used
by Hardware.Device.prepend. Arbitrary physical locations for the external
ports are allowed. Only internal scratch banks are numbered by rank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware.Device
open QuantumPuncture Structural.Control
open Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers (Layer)
open Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
variable {I O J H γ : Type} {n : ℕ}

def consecutive [Fintype J] [Rank J] (base : ℕ) (j : J) := base + Rank.position j

structure Placed {f : Fn I O} (a : Device f) (w : Wiring I O a.Room n)
    (src : I → ℕ) (dst : O → ℕ) (base : ℕ) : Prop where
  input : ∀ i, (w.src i).val = src i
  output : ∀ j, (w.dst j).val = dst j
  temp : ∀ j, (w.tmp j).val = base + @Rank.position a.Room a.finite a.rank j

variable {f : Fn I J} {g : Fn J O} {a : Device f} {b : Device g}
    {w : Wiring I O (Wiring.More a.Room J b.Room) n}
    {src : I → ℕ} {dst : O → ℕ} {base : ℕ} [Fintype J] [Rank J]

namespace Placed
variable (h : Placed (a.prepend b) w src dst base)

include h in
theorem middle (j : J) : (w.middle j).val = consecutive (base+a.bits) j := by
  have e := h.temp (.inr (.inl j))
  change (w.middle j).val = base + (a.bits + Rank.position j) at e
  rw [← Nat.add_assoc] at e
  exact e

include h in
theorem first :
    Placed a w.first src (consecutive (base+a.bits)) base :=
  ⟨h.input,h.middle,fun i => h.temp (.inl i)⟩

include h in
theorem second :
    Placed b w.second (consecutive (base+a.bits)) dst (base+a.bits+Fintype.card J) := by
  refine ⟨h.middle,h.output,fun i => ?_⟩
  have e := h.temp (.inr (.inr i))
  change (w.second.tmp i).val = base +
    (a.bits + (Fintype.card J + @Rank.position b.Room b.finite b.rank i)) at e
  simpa only [Nat.add_assoc] using e

end Placed

/-- Representation of a concrete reversible device, including its exact
budget fields. The emitted list may be shorter than the gate budget. -/
structure Realizes {q : Fn I O} (d : Device q) (erase : Local H n → Instruction γ)
    (inv : γ → γ) (src : I → ℕ) (dst : O → ℕ)
    (s t base : ℕ) (xs : List (Layer γ)) (last : Layer γ) : Prop where
  room : d.bits = Layers.bits xs last
  budget : d.gates = Layers.gates xs last
  emit : ∀ w : Wiring I O d.Room n, Placed d w src dst base →
    (d.emit w H).map erase = Layers.run inv last s t base xs

namespace Realizes

variable {erase : Local H n → Instruction γ} {inv : γ → γ} {s t : ℕ}
    {xs : List (Layer γ)} {l last : Layer γ}

theorem terminal {q : Fn I O} {d : Device q}
    (room : d.bits = last.bits) (budget : d.gates = last.gates)
    (emit : ∀ w : Wiring I O d.Room n, Placed d w src dst base →
      (d.emit w H).map erase = last.emit s t base) :
    Realizes d erase inv src dst s t base [] last :=
  ⟨by simpa [Layers.bits] using room,by simpa [Layers.gates] using budget,emit⟩

theorem prepend
    (dagger : ∀ z, erase (Local.dagger z) = Indexed.replace inv (erase z))
    (cells : Fintype.card J = l.cells)
    (head : Realizes a erase inv src (consecutive (base+l.bits)) s (base+l.bits) base [] l)
    (tail : Realizes b erase inv (consecutive (base+l.bits)) dst
      (base+l.bits) t (base+l.bits+l.cells) xs last) :
    Realizes (a.prepend b) erase inv src dst s t base (l::xs) last := by
  have bits : a.bits = l.bits := by simpa [Layers.bits] using head.room
  have gates : a.gates = l.gates := by simpa [Layers.gates] using head.budget
  refine ⟨?_,?_,?_⟩
  · rw [prepend_bits,Layers.bits_cons,bits,cells,tail.room]
  · rw [prepend_gates,Layers.gates_cons,gates,tail.budget]
  · intro w hw
    change Wiring I O (Wiring.More a.Room J b.Room) n at w
    have left := hw.first
    have right := hw.second
    rw [bits] at left right
    rw [cells] at right
    have invEq : (undo (a.emit w.first H)).map erase =
        Layers.backward inv ((a.emit w.first H).map erase) := by
      simp only [undo,Layers.backward,List.map_reverse,List.map_map,Function.comp_def,dagger]
    change (joined a b w H).map erase = _
    rw [joined,List.map_append,List.map_append,invEq,head.emit _ left,tail.emit _ right]
    rfl

end Realizes
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware.Device
