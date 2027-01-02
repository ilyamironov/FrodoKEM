import CoherentPayloadSweep
import MarkPinCount

/-! Lower bounds on the existing selector bank. The bound uses just one
row of the reversible tick and holds even at zero work width or time. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo.KEM (Profile)
open Source.Adaptive.Readout

theorem profile_bounds (p : Profile) :
    64000 ≤ Source.latchWidth p ∧ pinCount p ≤ 40000000 := by
  obtain ⟨l,v,g⟩ := p
  cases l <;> cases v <;> cases g <;> decide

private theorem payload_room (p : Profile) (w u b : ℕ) :
    u + 64000 + (b+3) ≤ Packed.Tick.payloadWidth p w u b := by
  have h := (profile_bounds p).1
  unfold Packed.Tick.payloadWidth Pulse.Payload.width
  omega

private theorem bill_room (p : Profile) (w u c b n : ℕ) [NeZero c] :
    (u+64000)*(2*(u*128000)+1) ≤ Packed.Tick.bill p w u c b n := by
  have h := (profile_bounds p).1
  have h₁ := payload_room p w u b
  have h₂ : u*128000 ≤ u*c*(Source.latchWidth p*2+7) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right u (Nat.pos_of_ne_zero (NeZero.ne c))) (by omega)
  unfold Packed.Tick.bill Packed.Tick.cellWidth Packed.Tick.unitSize Packed.gateSize
  exact Nat.mul_le_mul (by omega) (by omega)

/-- A profile-independent reserve for user-dependent logic, fixed-depth
work registers and the one-hot record index. -/
theorem room_large (p : Profile) (w u c q : ℕ) [NeZero u] [NeZero c] :
    1000000000*(u+1) + 100000*(u+1)^2 + (4*q+3) ≤
      Packed.Tick.Sweep.wires p w u c q (2*q) := by
  have hu := Nat.pos_of_ne_zero (NeZero.ne u)
  have h := bill_room p w u c (4*q) q
  have h₁ := payload_room p w u (4*q)
  have h₂ : 1000000000*(u+1) + 100000*(u+1)^2 ≤
      3 * Packed.Tick.bill p w u c (4*q) q := by
    ring_nf at h ⊢
    omega
  unfold Packed.Tick.Sweep.wires Packed.Tick.space
  rw [Nat.add_mul q 1, one_mul]
  omega

/-- The operand pins, user bits, recursion stack, reversible scratch
and two extra flags fit in the original selector register. -/
theorem room (p : Profile) (w u c q : ℕ) [NeZero u] [NeZero c] :
    u*pinCount p + u + 4*1000000 + 3*(10000*(u+1)^2)+2 ≤
      Packed.Tick.Sweep.wires p w u c q (2*q) := by
  have h := Nat.mul_le_mul_left u (profile_bounds p).2
  have h₁ := room_large p w u c q
  omega

end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
