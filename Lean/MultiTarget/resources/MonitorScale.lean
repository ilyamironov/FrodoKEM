import MonitorSample
import MonitorSplit
import MonitorPrice

/-! The execution bound uses the length of the selected instruction circuit,
not the clock of the full listing printer. All coefficients here are absolute.
Printing and parsing are accounted for separately. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {q u c r m l : ℕ}

theorem pass_calls (hp : 1 ≤ m) (hq : q ≤ m) (hu : u ≤ m) (hc : c ≤ m) :
    (1+8*q)*(4*q)*c + (8*q+2)*(2*u+1) ≤ 66*m^3 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (show 1+8*q ≤ 9*m by omega)
    (show 4*q ≤ 4*m by omega)) hc
  have k := Nat.mul_le_mul (show 8*q+2 ≤ 10*m by omega) (show 2*u+1 ≤ 3*m by omega)
  have := Nat.pow_le_pow_right hp (show 2 ≤ 3 by decide)
  apply (Nat.add_le_add h k).trans
  ring_nf
  omega

theorem capacity_bound (hp : 1 ≤ m) (hq : q ≤ m) (hu : u ≤ m) (hc : c ≤ m) (hr : r ≤ m) :
    capacity q u c r ≤ 198*m^4 :=
  (Nat.mul_le_mul (show 2*r+1 ≤ 3*m by omega) (pass_calls hp hq hu hc)).trans (le_of_eq (by ring))

theorem gates_bound (hp : 1 ≤ m) (hl : l ≤ m) : gates m l ≤ 147000000000*m^12 := by
  have a := Nat.pow_le_pow_right hp (show 1 ≤ 10 by decide)
  have h6 := Nat.pow_le_pow_right hp (show 6 ≤ 11 by decide)
  have h1 := Nat.pow_le_pow_right hp (show 1 ≤ 11 by decide)
  have h11 := Nat.pow_le_pow_right hp (show 11 ≤ 12 by decide)
  simp only [pow_one] at a h1
  have n : passBound m l ≤ 29254865540*m^11 :=
    (Nat.mul_le_mul_left (4*m) (show l+7313716384*m^10 ≤ 7313716385*m^10 by omega)).trans
      (le_of_eq (by ring))
  have k := Nat.mul_le_mul_left (m+m)
    (show passBound m l+479437*m^6+passBound m l ≤ 58510210517*m^11 by omega)
  unfold gates total
  ring_nf at k ⊢
  omega

theorem evaluation_bound (p : Profile) {t : ℕ} (hp : 1 ≤ m) (hh : portWidth p ≤ m)
    (ht : t ≤ 198*m^4) :
    seedBits t (bits p) ≤ 396*m^5 ∧ queryWork t (bits p) ≤ 8713*m^7 := by
  have hb : bits p ≤ m := by unfold portWidth at hh; omega
  have h1 := Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  have h2 := Nat.pow_le_pow_right hp (show 2 ≤ 3 by decide)
  have h3 := Nat.pow_le_pow_right hp (show 3 ≤ 7 by decide)
  simp only [pow_one] at h1
  have square := Nat.pow_le_pow_left hb 2
  have cube := Nat.pow_le_pow_left hb 3
  have d : 6*(bits p)^3+2*(bits p)^2+3*bits p ≤ 11*m^3 := by omega
  constructor
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht) hb).trans (le_of_eq (by ring))
  · unfold queryWork
    have x := Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) d
    ring_nf at x ⊢
    omega

theorem storage_bound (p : Profile) {t w : ℕ} (hp : 1 ≤ m) (hh : portWidth p ≤ m)
    (ht : t ≤ 198*m^4) (hw : w ≤ 70356342*m^10) (hq : q ≤ m) :
    AddressWire.space p (w+1) t + (2*(q+q)+2 + (portWidth p + AddressWire.width p (w+1))) ≤
      141000000*m^10 := by
  have he : AddressWire.extra p ≤ m := by unfold AddressWire.extra; unfold portWidth at hh; omega
  obtain ⟨s,v⟩ := evaluation_bound p hp hh ht
  have h1 := Nat.pow_le_pow_right hp (show 1 ≤ 10 by decide)
  have h5 := Nat.pow_le_pow_right hp (show 5 ≤ 10 by decide)
  have h7 := Nat.pow_le_pow_right hp (show 7 ≤ 10 by decide)
  simp only [pow_one] at h1
  unfold AddressWire.space AddressWire.width
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
