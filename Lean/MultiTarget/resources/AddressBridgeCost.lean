import AddressBridgeRoute
import AddressWireCost
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

variable {e : Header p ≃ D × Bits n} (f : Router e) (dst : Fin n ↪ Fin w)

theorem exchange_cost (q : ℕ) : (exchange f dst).length = 3*n ∧
    charge q (exchange f dst) = 3*n ∧
    ∀ x y, (run (exchange f dst)).weighted x y 0 = 0 := by
  have aux (js : List (Fin n)) : (sweep f dst js).length = 3*js.length ∧
      charge q (sweep f dst js) = 3*js.length ∧
      ∀ x y, (run (sweep f dst js)).weighted x y 0 = 0 := by
    induction js with
    | nil => exact ⟨rfl,rfl,fun _ _ => rfl⟩
    | cons j js ih =>
      change (swap f dst j ++ sweep f dst js).length = _ ∧
        charge q (swap f dst j ++ sweep f dst js) = _ ∧
        ∀ x y, (run (swap f dst j ++ sweep f dst js)).weighted x y 0 = 0
      rw [List.length_append,charge_append,ih.1,ih.2.1,List.length_cons,Nat.mul_succ,
        Nat.add_comm _ 3]
      refine ⟨rfl,rfl,?_⟩
      intro x y
      rw [weighted_append,ih.2.2]
      rfl
  simpa only [exchange,List.length_finRange] using aux (List.finRange n)

theorem lengthT (src : Fin (keyBits p) → Fin w) (dest : Fin (rowBits p) ↪ Fin w) :
    (lookupT (p:=p) src dest).length = 6*rowBits p + 2*keyBits p + 1 := by
  simp only [lookupT,List.length_append,(exchange_cost (sharedRouter p) dest 0).1,
    invokeT,routeT,transfers,List.length_map,List.length_finRange,List.length_singleton]
  omega

theorem lengthH (src : Fin (bits p) → Fin w) (dest : Fin (p.secBytes*8) ↪ Fin w) :
    (lookupH (p:=p) src dest).length = 6*(p.secBytes*8) + 2*bits p + 1 := by
  simp only [lookupH,List.length_append,(exchange_cost (hashRouter p) dest 0).1,
    invokeH,routeH,transfers,List.length_map,List.length_finRange,List.length_singleton]
  omega

theorem chargeT (src : Fin (keyBits p) → Fin w) (dest : Fin (rowBits p) ↪ Fin w) (q : ℕ) :
    charge q (lookupT (p:=p) src dest) =
      6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 := by
  obtain ⟨ht,_,_⟩ := transfers_cost (p:=p) q Sum.inl src (List.finRange _)
  simp only [lookupT,charge_append,(exchange_cost (sharedRouter p) dest q).2.1,
    invokeT,routeT,ht,List.length_finRange]
  rw [show charge q [Instr.queryT (p:=p) (w:=w)] = 6*(8*p.seedSEBytes)+1 from rfl]
  omega

theorem chargeH (src : Fin (bits p) → Fin w) (dest : Fin (p.secBytes*8) ↪ Fin w) (q : ℕ) :
    charge q (lookupH (p:=p) src dest) =
      6*(p.secBytes*8) + 2*bits p + (2 * reversibleGates (basis p) (2*q)+p.secBytes*8) := by
  obtain ⟨ht,_,_⟩ := transfers_cost (p:=p) q Sum.inr src (List.finRange _)
  simp only [lookupH,charge_append,(exchange_cost (hashRouter p) dest q).2.1,
    invokeH,routeH,ht,List.length_finRange]
  rw [show charge q [Instr.queryH (p:=p) (w:=w)] =
    2 * reversibleGates (basis p) (2*q)+p.secBytes*8 from rfl]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
