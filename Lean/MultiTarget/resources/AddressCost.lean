import AddressExecution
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

open Simulation
open Binary (Listing Probe instructions probeInstructions emit emit_lb)
local notation "live" => portWidth p + width p (w+1)

private theorem charging (xs : List (Instr p (w+1))) (t q : ℕ) :
    bill q xs ≤ (xs.length+1)*tariffs p w t q := by
  have h := bill_bound xs q
  have hk : 1 ≤ tariffs p w t q := by unfold tariffs flagRate; omega
  rw [Nat.succ_mul]
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hk)

private theorem trace_bound (cs : List (Probe p w)) (t q : ℕ) :
    (cs.map (probeFee q)).sum ≤
      (2*(cs.map probeInstructions).sum + 4*cs.length)*tariffs p w t q := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    have h := Nat.add_le_add (Nat.add_le_add (charging a.before t q)
      (Nat.mul_le_mul_left 2 (charging a.test t q))) (charging a.oracle t q)
    simp only [List.map_cons,List.sum_cons,List.length_cons,probeFee,probeInstructions]
    apply (Nat.add_le_add h ih).trans
    rw [← Nat.mul_assoc 2,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem pass_bound (l : Listing p w) (t q : ℕ) :
    passFee q l ≤ (4*instructions l + 10*l.probes.length + 7)*tariffs p w t q := by
  let k := tariffs p w t q
  have f := elementary t (binary p (width p (w+1)) (pack p _ (empty p,initial p _))) true
  have flag : flagRate t live ≤ k := Nat.le_add_left _ _
  have h1 : 1 ≤ k := by unfold k tariffs flagRate; omega
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (charging l.boot t q)
      (Nat.mul_le_mul_left 2 (Nat.add_le_add (trace_bound l.probes t q) (charging l.tail t q))))
    (Nat.mul_le_mul_left (2*l.probes.length+1) (f.2.2.1.trans flag))) (f.2.1.trans flag))
    (Nat.mul_le_mul_left 2 h1)
  rw [Nat.mul_one] at h
  apply h.trans
  apply le_trans (b:=(l.boot.length + 4*(l.probes.map probeInstructions).sum +
    2*l.tail.length + 10*l.probes.length + 7)*k)
  · unfold k
    exact le_of_eq (by ring)
  exact Nat.mul_le_mul_right _ (by unfold instructions; omega)

theorem bound (l : Listing p w) (i t q g : ℕ) (len : (emit l).length ≤ g) :
    fee q i l ≤ ((2*i+1)*(3*g)+2*i)*tariffs p w t q := by
  have fl : flagRate t live ≤ tariffs p w t q := Nat.le_add_left _ _
  have f := elementary t (binary p (width p (w+1)) (pack p _ (empty p,initial p _))) false
  have n : 4*instructions l + 10*l.probes.length + 7 ≤ 3*g := by have := emit_lb l; omega
  have visits := (pass_bound l t q).trans (Nat.mul_le_mul_right _ n)
  apply (Nat.add_le_add (Nat.mul_le_mul_left (2*i+1) visits)
    (Nat.mul_le_mul_left i (Nat.add_le_add (f.2.1.trans fl) (f.1.trans fl)))).trans
  exact le_of_eq (by ring)

/-- The seed is sized for all passes and retained during the adjoints. -/
def depth (g r : ℕ) := (2*r+1)*(3*g)

def cost (p : Profile) (w t g r : ℕ) :=
  seedBits (depth g r) (bits p) + (depth g r + 2*r)*tariffs p w t (depth g r)

def memory (p : Profile) (w t g r : ℕ) :=
  space p (w+1) (depth g r) + (2*t+2 + (portWidth p + width p (w+1)))

theorem limit (l : Listing p w) (t g r i : ℕ) (hi : i ≤ r) (len : (emit l).length ≤ g) :
    (2*i+1)*((decoded (p:=p) (w:=w) run (emit l)).compile t).program.calls ≤ depth g r ∧
    seedBits (depth g r) (bits p) + fee (depth g r) i l ≤ cost p w t g r ∧
    (Storage.bits (Space p (w+1)) + (portWidth p+1) +
      Horner.scratch p (2*depth g r) + seedBits (depth g r) (bits p)) +
      (2*t+2 + live) ≤ memory p w t g r := by
  have d : 2*i+1 ≤ 2*r+1 := by omega
  exact ⟨Nat.mul_le_mul d ((calls l t).trans (Nat.mul_le_mul_left 3 len)),
    Nat.add_le_add_left ((bound l i t _ g len).trans (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_right _ d) (Nat.mul_le_mul_left 2 hi)))) _,
    Nat.add_le_add_right (charged l.boot (depth g r)).2 _⟩

theorem polynomial_cost {P : ℕ → Profile} {W T G R : ℕ → ℕ}
    (hp : Poly fun i => portWidth (P i)) (hw : Poly W) (ht : Poly T)
    (hg : Poly G) (hr : Poly R) :
    (Poly fun i => cost (P i) (W i) (T i) (G i) (R i)) ∧
    Poly fun i => memory (P i) (W i) (T i) (G i) (R i) := by
  have hd : Poly fun i => depth (G i) (R i) :=
    (((Poly.const 2).mul hr).add (Poly.const 1)).mul ((Poly.const 3).mul hg)
  have hb : Poly fun i => bits (P i) := hp.of_le fun i => by unfold portWidth; omega
  have hs : Poly fun i => 8*(P i).seedSEBytes :=
    hp.of_le fun i => by unfold portWidth keyBits; omega
  have he : Poly fun i => extra (P i) := hp.of_le fun i => by unfold extra portWidth; omega
  have wires := hp.add (he.add (hw.add (Poly.const 1)))
  obtain ⟨query,seed⟩ := finite_coins hd hb
  have k := ((localRate_poly hp).add (((Poly.const 6).mul hs).add (Poly.const 1))).add query
  have f := flagRate_poly ht wires
  have liveSpace := (polynomial hp (hw.add (Poly.const 1)) hd hg).2
  exact ⟨seed.add ((hd.add ((Poly.const 2).mul hr)).mul (k.add f)),
    liveSpace.add ((((Poly.const 2).mul ht).add (Poly.const 2)).add wires)⟩

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
