import AddressWirePhysical
import Preservation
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

/-! Charge the two indexed operations at the cost of their local CNOT,
a shared request at two switched traversals plus one query, and the
private request at the measured reversible gate count. -/
open Simulation

def Instr.price (q : ℕ) : Instr p w → ℕ
  | .legacy g => g.physical q
  | .write i j => (writeGate i j).gates (portWidth p)
  | .read j i => (readGate j i).gates (portWidth p)
  | .queryT => 2*WidePort.Switch.pattern.length*(8*p.seedSEBytes)+1
  | .queryH => 2*reversibleGates (basis p) (2*q)+p.secBytes*8

def charge (q : ℕ) (xs : List (Instr p w)) := (xs.map (Instr.price q)).sum
def bill (q : ℕ) (xs : List (Instr p w)) := charge q xs + 1

theorem legacy_charge (q : ℕ) (xs : List (Op p w)) :
    bill q (xs.map Instr.legacy) = blockPhysical q xs := by
  rw [bill,charge,List.map_map]
  rfl

theorem price_private (c : Coins p q) (x : Bits (bits p)) (b : Bits (p.secBytes*8)) :
    (Instr.queryH (p:=p) (w:=w)).price q = (WidePort.machine c x b).2 ∧
    (WidePort.machine c x b).2 ≤ queryWork q (bits p) := by
  rw [(WidePort.measured c x b).2]
  exact ⟨rfl,hash_cost p q⟩

theorem transfers_cost (q : ℕ) (port : Fin n → Pin p) (src : Fin n → Fin w) (js : List (Fin n)) :
    charge q (transfers port src js) = js.length ∧
    (run (transfers port src js)).weighted 1 0 0 = 0 ∧
    (run (transfers port src js)).weighted 0 1 0 = 0 := by
  induction js with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons j js ih =>
    rcases ih with ⟨cost,priv,pub⟩
    change 1 + charge q (transfers port src js) = _ ∧
      0 + (run (transfers port src js)).weighted 1 0 0 = 0 ∧
      0 + (run (transfers port src js)).weighted 0 1 0 = 0
    rw [cost,priv,pub,List.length_cons,Nat.add_comm]
    exact ⟨rfl,rfl,rfl⟩

theorem charge_append (q : ℕ) (xs ys : List (Instr p w)) :
    charge q (xs ++ ys) = charge q xs + charge q ys := by
  simp only [charge,List.map_append,List.sum_append]

theorem weighted_append (xs ys : List (Instr p w)) (v x : ℕ) :
    (run (xs ++ ys)).weighted v x 0 = (run xs).weighted v x 0 + (run ys).weighted v x 0 := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons a xs ih =>
    rw [List.cons_append,run,run,Program.weighted,Program.weighted,ih,Nat.add_assoc]

theorem queries (c : Coins p q) (xs : List (Instr p w)) :
    (compile c xs).queries = (run xs).weighted 0 1 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have step : (physical c a).queries = a.lower.weighted 0 1 0 := by
      cases a with
      | legacy g => exact Program.weighted_lower _ _ 1 0
      | _ => rfl
    exact congrArg₂ Nat.add step ih

theorem public_cost (c : Coins p q) (src : Fin (keyBits p) → Fin w) :
    bill q (invokeT (p:=p) src) = 2*keyBits p + 6*(8*p.seedSEBytes)+2 ∧
    (run (invokeT (p:=p) src)).calls = 0 ∧
    (compile c (invokeT src)).queries = 1 := by
  obtain ⟨ht,hp,hs⟩ := transfers_cost (p:=p) q Sum.inl src (List.finRange _)
  erw [queries c,Program.weighted_calls]
  simp only [bill,invokeT,routeT,charge_append,ht,List.length_finRange]
  erw [weighted_append,weighted_append,weighted_append _ _ 0 1,weighted_append _ _ 0 1,hp,hs]
  change keyBits p + (6*(8*p.seedSEBytes)+1+0) + keyBits p + 1 = _ ∧ _
  exact ⟨by omega,rfl,rfl⟩

theorem private_cost (c : Coins p q) (src : Fin (bits p) → Fin w) :
    bill q (invokeH (p:=p) src) ≤ 2*bits p + queryWork q (bits p)+1 ∧
    (run (invokeH (p:=p) src)).calls = 1 ∧
    (compile c (invokeH src)).queries = 0 := by
  obtain ⟨ht,hp,hs⟩ := transfers_cost (p:=p) q Sum.inr src (List.finRange _)
  erw [queries c,Program.weighted_calls]
  simp only [bill,invokeH,routeH,charge_append,ht,List.length_finRange]
  erw [weighted_append,weighted_append,weighted_append _ _ 0 1,weighted_append _ _ 0 1,hp,hs]
  change bits p + (2*reversibleGates (basis p) (2*q)+p.secBytes*8+0) + bits p + 1 ≤ _ ∧ _
  exact ⟨by have := hash_cost p q; omega,rfl,rfl⟩

def rate (p : Profile) (q : ℕ) :=
  localRate (portWidth p) + (6*(8*p.seedSEBytes)+1) + queryWork q (bits p)

theorem price_bound (g : Instr p w) (q : ℕ) : g.price q ≤ rate p q := by
  have one : 1 ≤ localRate (portWidth p) := by unfold localRate; omega
  have hash := hash_cost p q
  unfold rate
  cases g with
  | legacy g =>
    rw [Instr.price]
    cases g with
    | localGate l => rw [Op.physical];have := (l.price (portWidth p)).1;omega
    | _ => rw [Op.physical];omega
  | queryH => rw [Instr.price];omega
  | queryT => exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  | _ => exact one.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem bill_bound (xs : List (Instr p w)) (q : ℕ) :
    bill q xs ≤ xs.length * rate p q + 1 := by
  apply Nat.succ_le_succ
  induction xs with
  | nil => simp [charge]
  | cons a xs ih =>
    change a.price q + charge q xs ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (price_bound a q)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
