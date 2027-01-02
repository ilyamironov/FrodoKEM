import RoutePlace

/-! Exact charges and seed independence for any block built from the
elementary X, CNOT and Toffoli alphabet on the common register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n : ℕ}
  (xs : List (AddressWire.Instr p n)) (h : ∀ g ∈ xs, MarkGate.Elementary g)

private theorem single (g : AddressWire.Instr p n) (e : MarkGate.Elementary g)
    (fee a b : ℕ) :
    g.price fee = 1 ∧ g.lower.weighted a b 0 = 0 := by
  cases g with
  | legacy op =>
    cases op with
    | localGate gate =>
      cases gate <;> first | exact ⟨rfl,rfl⟩ | exact False.elim e
    | _ => exact False.elim e
  | _ => exact False.elim e

include h

theorem elementary_charge (fee : ℕ) : AddressWire.charge fee xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    change g.price fee + AddressWire.charge fee xs = _
    rw [(single g (h _ List.mem_cons_self) fee 0 0).1,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,Nat.add_comm]

theorem elementary_price (fee : ℕ) : AddressWire.charge fee xs ≤ xs.length :=
  (elementary_charge xs h fee).le

theorem elementary_weighted (a b : ℕ) : (AddressWire.run xs).weighted a b 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    change g.lower.weighted a b 0 + (AddressWire.run xs).weighted a b 0 = 0
    rw [(single g (h _ List.mem_cons_self) 0 a b).2,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Nat.add_zero]

theorem elementary_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run xs).calls = 0 ∧ (AddressWire.compile coin xs).queries = 0 := by
  rw [Program.weighted_calls,AddressWire.queries]
  exact ⟨elementary_weighted xs h 1 0,elementary_weighted xs h 0 1⟩

theorem elementary_seeded {t : ℕ} (coin : Coins p t) (T : Table p) :
    (AddressWire.compile coin xs).run T =
      Assembly.gate (PrivateCoins.eval coin) T (AddressWire.run xs) := by
  have eq : AddressWire.compile coin xs = (AddressWire.run xs).lower (PrivateCoins.eval coin) := by
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      have e := h g List.mem_cons_self
      rw [AddressWire.compile,AddressWire.run,Program.lower,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      cases g <;> first | rfl | exact False.elim e
  rw [eq]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
