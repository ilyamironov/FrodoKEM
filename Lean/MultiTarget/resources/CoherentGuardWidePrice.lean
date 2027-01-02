import CoherentGuardPrice
import CoherentGuardWide
import WideTurnTime

/-! Explicit costs of enabling a compact step. Each controlled fixed
gate is charged at the supplied local tariff, and each uncontrolled
shared lookup at the supplied row tariff. The added Toffolis are
counted separately. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Common
open QuantumChallengeCell QuantumSparseStorage.SlotGates Physical
open WidePort.Sparse.Turn (plan)
open BitSparse.Packed (Step reserveSize meaning)
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ} (c : Coins p t) (T : Table p)

namespace Direct

open WidePort WidePort.Sparse WidePort.Sparse.Turn
open BitSparse BitSparse.Packed
open Figure5LimitedEncoding (bits)

theorem plain_locals {r : ℕ} (xs : List (Op p r)) (h : Wide.IsLocal xs) :
    ((block xs).lower (PrivateCoins.eval c)).locals = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨v,rfl⟩ := h g List.mem_cons_self
    change 1 + ((block gs).lower (PrivateCoins.eval c)).locals = _
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons]
    omega

theorem list_locals {r : ℕ} (xs : List (Op p r)) :
    (Full.compile c xs).locals ≤ xs.length * (expansion p + 1) + 1 := by
  induction xs with
  | nil => change 1 ≤ 0 * _ + 1; omega
  | cons g gs ih =>
    have first : (Full.lower c g).locals ≤ expansion p + 1 := by
      cases g with
      | localGate v =>
        rw [Full.lower,plain_locals c _ (Wide.one_local _)]
        exact Nat.succ_le_succ (Wide.one_length _)
      | shared => exact Nat.zero_le _
      | _ => exact Nat.le_add_left _ _
    change (Full.lower c g).locals + (Full.compile c gs).locals ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

def limit {w : ℕ} (s : Step p w d) (q : ℕ) :=
  sizeBound (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p)
    (bits p) w q s.commands.length s.query

theorem local_limit (s : Step p w d) :
    (execute w q k l le c s).locals ≤ limit s q * (expansion p + 1) + 4 := by
  rw [(passive w q k l le c s).2]
  have len := (BitSparse.price q (room p w q k) le s.commands 0).1
  rw [action_cost] at len
  have pre := (list_locals c (commands q (room p w q k) le s.commands)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (expansion p + 1) len) 1)
  have mid := (list_locals c (Held.middle p w q k)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (expansion p + 1) (Held.middle_cost p w q k)) 1)
  unfold plan limit sizeBound
  cases s.query
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact pre.trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)
  · simp only [ite_true]
    let front := Full.compile c (commands q (room p w q k) le s.commands)
    change front.locals + (1 + ((Full.compile c (Held.middle p w q k)).locals + 1)) ≤ _
    rw [Nat.add_mul]
    unfold front
    omega

def stepTime (port row count tariff localTariff : ℕ) :=
  (count * (17*port + 15 + 1) + 4) * localTariff + 2*count*(row+tariff)

theorem guarded_price (s : Step p w d) (tariff localTariff : ℕ) :
    (guarded w q k l le c s).queries ≤ 2 * limit s q ∧
    (execute w q k l le c s).guardTime tariff localTariff ≤
      stepTime (portWidth p) (rowBits p) (limit s q) tariff localTariff := by
  have count : (plan w q k le c s).queries ≤ limit s q := (priced w q k le c s tariff).2.1
  rw [guarded_queries]
  have raw := Shared.Circuit.control_budget (rowBits p) (execute w q k l le c s)
    (width_fit w q k l le c s) tariff localTariff
  refine ⟨Nat.mul_le_mul_left 2 count,raw.2.1.trans ?_⟩
  rw [(passive w q k l le c s).1]
  exact Nat.add_le_add (Nat.mul_le_mul_right localTariff (local_limit w q k l le c s))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count))

theorem stepTime_poly {port row count tariff localTariff : ℕ → ℕ}
    (hp : Poly port) (hr : Poly row) (hc : Poly count) (ht : Poly tariff) (hl : Poly localTariff) :
    Poly fun i => stepTime (port i) (row i) (count i) (tariff i) (localTariff i) := by
  have gates := (((Poly.const 17).mul hp).add (Poly.const 15)).add (Poly.const 1)
  exact (((hc.mul gates).add (Poly.const 4)).mul hl).add (((Poly.const 2).mul hc).mul (hr.add ht))

end Direct
end Common
end
end Frodo.Security.SeedOnly.UniformGate.Wide
