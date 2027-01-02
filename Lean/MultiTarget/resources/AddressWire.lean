import AddressWireSafe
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

/-! Whole-list bounds. Work-space counts include both extra address
buses, the header equality ladder, the private evaluator's scratch,
and the coefficient bits. -/
open Simulation

def time (p : Profile) (q n : ℕ) := seedBits q (bits p) + (n*rate p q+1)
def space (p : Profile) (w q : ℕ) :=
  portWidth p + width p w + (portWidth p+1) + queryWork q (bits p) + seedBits q (bits p)

theorem charged (xs : List (Instr p w)) (q : ℕ) :
    seedBits q (bits p) + bill q xs ≤ time p q xs.length ∧
    Storage.bits (Space p w) + (portWidth p+1) + Horner.scratch p (2*q) + seedBits q (bits p) ≤
      space p w q := by
  have scratch : Horner.scratch p (2*q) ≤ queryWork q (bits p) := by
    have := Horner.scratch_bound p (2*q)
    have := hash_cost p q
    omega
  exact ⟨Nat.add_le_add_left (bill_bound xs q) _, Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (space_bound p w) _) scratch) _⟩

theorem polynomial {P : ℕ → Profile} {W Q N : ℕ → ℕ}
    (hp : Poly fun i => portWidth (P i)) (hw : Poly W) (hq : Poly Q) (hn : Poly N) :
    (Poly fun i => time (P i) (Q i) (N i)) ∧ Poly fun i => space (P i) (W i) (Q i) := by
  have hb : Poly fun i => bits (P i) := hp.of_le fun i => by unfold portWidth; omega
  have hs : Poly fun i => 8*(P i).seedSEBytes :=
    hp.of_le fun i => by unfold portWidth keyBits;omega
  have ex : Poly fun i => extra (P i) := hp.of_le fun i => by unfold extra portWidth;omega
  obtain ⟨query,seed⟩ := finite_coins hq hb
  have k := ((localRate_poly hp).add (((Poly.const 6).mul hs).add (Poly.const 1))).add query
  exact ⟨seed.add ((hn.mul k).add (Poly.const 1)),
    (((hp.add (ex.add hw)).add (hp.add (Poly.const 1))).add query).add seed⟩

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
