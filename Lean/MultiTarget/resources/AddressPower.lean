import AddressBudget
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

open Simulation UniformCircuit MatrixOracle
set_option maxHeartbeats 900000

private theorem poly5 {m : ℕ} (h : 1 ≤ m) :
    queryWork ((2*m+1)*(3*m)) m ≤ 397*m^5 := by
  have a := Nat.pow_le_pow_right h (show 1 ≤ 5 by decide)
  have b := Nat.pow_le_pow_right h (show 2 ≤ 5 by decide)
  have c := Nat.pow_le_pow_right h (show 3 ≤ 5 by decide)
  have d := Nat.pow_le_pow_right h (show 4 ≤ 5 by decide)
  simp only [pow_one] at a
  unfold queryWork
  ring_nf
  omega

theorem kernel_bounds (p : Profile) {w t g r m : ℕ} (h : 1 ≤ m)
    (hp : portWidth p ≤ m) (hw : w ≤ m) (ht : t ≤ m) (hg : g ≤ m) (hr : r ≤ m) :
    cost p w t g r ≤ 5166*m^7 ∧ memory p w t g r ≤ 429*m^5 := by
  have hb : bits p ≤ m := by unfold portWidth at hp; omega
  have hs : 8*p.seedSEBytes ≤ m := by unfold portWidth keyBits at hp; omega
  have he : extra p ≤ m := by unfold extra; unfold portWidth at hp; omega
  have hd : depth g r ≤ (2*m+1)*(3*m) := by unfold depth; gcongr
  have hq : queryWork (depth g r) (bits p) ≤ 397*m^5 := by
    apply le_trans _ (poly5 h)
    unfold queryWork
    gcongr
  have seed : seedBits (depth g r) (bits p) ≤ 18*m^3 := by
    calc
      _ ≤ 2*((2*m+1)*(3*m))*m := by unfold seedBits; gcongr
      _ ≤ 18*m^3 := by
        have e := Nat.pow_le_pow_right h (show 2 ≤ 3 by decide)
        ring_nf
        omega
  have a := Nat.pow_le_pow_right h (show 1 ≤ 5 by decide)
  simp only [pow_one] at a
  have b := Nat.pow_le_pow_right h (show 3 ≤ 5 by decide)
  have k : tariffs p w t (depth g r) ≤ 468*m^5 := by
    unfold tariffs rate localRate flagRate width
    omega
  constructor
  · have visits : depth g r + 2*r ≤ 11*m^2 := by
      have e := Nat.pow_le_pow_right h (show 1 ≤ 2 by decide)
      simp only [pow_one] at e
      ring_nf at hd
      omega
    apply (Nat.add_le_add seed (Nat.mul_le_mul visits k)).trans
    have c := Nat.pow_le_pow_right h (show 3 ≤ 7 by decide)
    ring_nf
    omega
  · unfold memory space width
    omega

theorem parse_bounds (p : Profile) {w g m : ℕ} (h : 1 ≤ m)
    (hp : portWidth p ≤ m) (hw : w ≤ m) (hg : g ≤ m) :
    Binary.Paid.time p w g ≤ 1216*m^2 ∧ Binary.Paid.space p w g ≤ 380*m^2 := by
  have slot_le : slot p w g ≤ 38*m := by unfold slot; omega
  have size : g + 1 ≤ 2*m := by omega
  constructor
  · exact (Nat.mul_le_mul size (Nat.mul_le_mul_left 16 slot_le)).trans (le_of_eq (by ring))
  · exact (Nat.mul_le_mul size (Nat.mul_le_mul_left 5 slot_le)).trans (le_of_eq (by ring))

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
