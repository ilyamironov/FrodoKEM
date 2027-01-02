import AddressFramePrint
import AddressMeter

/-! Varying-profile size bounds and costs for the uniform framing pass.
The state count includes all combinations of the staging alphabet,
the drain position, and the continuation (including a halted one). -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}

variable {P : ℕ → Profile} {W : ℕ → ℕ}

theorem lineCap_poly (hw : Poly W) (hp : Poly (fun n => portWidth (P n))) :
    Poly (fun n => lineCap (P n) (W n)) :=
  (Poly.const 3).add ((Poly.const 2).mul ((((Poly.const 3).mul hw).add (Poly.const 3)).mul
    ((Poly.const 23).add ((Poly.const 2).mul hp))))

theorem emit_poly_iff (l : ∀ n, Listing (P n) (W n))
    (hw : Poly W) (hp : Poly (fun n => portWidth (P n))) :
    Poly (fun n => (emit (l n)).length) ↔
      Poly (fun n => instructions (l n)) ∧ Poly (fun n => (l n).probes.length) := by
  constructor
  · intro h
    exact ⟨h.of_le fun n => by have := emit_lb (l n); omega,
      h.of_le fun n => by have := emit_lb (l n); omega⟩
  · rintro ⟨hi,hq⟩
    have payload := hi.mul (lineCap_poly hw hp)
    exact (((((Poly.const 2).mul payload).add
      ((Poly.const 4).mul hq)).add hw).add (Poly.const 4)).of_le (fun n => emit_bound (l n))

namespace Printers

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {l : ∀ n, X n → Listing p (W n)}
  (m : Printers input l)

theorem states :
    m.uniform.machine.states = 16*m.script.uniform.machine.states + 15 := by
  change Fintype.card (Framing.split.State m.script.uniform.machine) = _
  simp only [Transducer.State,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_unit,Fintype.card_fin,Framing.Symbol,Fintype.card_bool,
    show Framing.split.width = 2 by rfl]
  ring

def frameSpace (s n b t : ℕ) := 16*s + 16 + 3*(n+b+3) + 32*t

theorem space (n b : ℕ) : m.uniform.space n b =
    frameSpace m.script.uniform.machine.states n b (m.script.time n 0) := by
  unfold Uniform.space Machine.space frameSpace
  rw [states,time,show symbolWidth Bool = 1 by decide]
  omega

theorem space_bound (n : ℕ) (x : X n) {b k : ℕ} (h : (input n x).length ≤ b)
    (hk : k ≤ m.script.time n 0 * 4) :
    (m.uniform.machine.run n (input n x) k).space ≤
      frameSpace m.script.uniform.machine.states n b (m.script.time n 0) := by
  rw [← space]
  exact m.uniform.space_bound n x h hk

theorem space_poly {size : ℕ → ℕ} (h : Poly size) :
    Poly (fun n => frameSpace m.script.uniform.machine.states n (size n) (m.script.time n 0)) := by
  exact (m.uniform.space_poly h).of_le fun n => (m.space n _).ge

theorem lower (n : ℕ) (x : X n) :
    instructions (l n x) + (l n x).probes.length + 1 ≤ m.script.time n 0 := by
  have hu := m.uniform.length n x
  rw [time] at hu
  have hl := emit_lb (l n x)
  omega

end Printers

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
