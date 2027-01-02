import PackedShadowColumn
import PackedShadowCost

/-! Compare two representations for exactly the same packet and
one-opcode source. The quantitative upper bound uses actual parsed
instructions, the measured hash tariff and the count of private calls. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix
open PackedDetector (A anyOf anyOf_eval anyOf_nodes)
open BitRecord.Reply.Digest (bank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

open QuantumChallengeCell QuantumSparseStorage.SlotGates
open AddressSupport (one packet)

theorem calls (z : Packet p u c) (w : ℕ) :
    (block (ops z w)).calls = 2*u := by
  have localOnly {t : ℕ} (xs : List (Local (Header p) t)) :
      (block (xs.map Op.localGate)).weighted 1 0 0 = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change 0 + (block (xs.map Op.localGate)).weighted 1 0 0 = 0
      rw [ih]
  rw [Program.weighted_calls,ops,Placement.cat_calls,compute,localOnly,Nat.add_zero,
    pre,BitSparse.Project.onBank,Placement.weighted_lift,← Program.weighted_calls]
  exact BitRecord.Reply.Digest.Rows.calls _ _

theorem parsed_price (z : Packet p u c) (w : ℕ) :
    let code := Placement.tokens (ops z w)
    let t := (parse (width z w) code).boot
    t.calls = 2*u ∧ (ops z w).length ≤ lengthBound p u c ∧
    blockPhysical t.calls (ops z w) ≤ gateBound p u c (2*u) ∧
    portWidth p + (width z w + 1) = portWidth p + wires p u c w ∧
    (Demand.Binary.encode code).length ≤ tokenBound p u c w := by
  dsimp only
  rw [Placement.parsed,calls]
  exact ⟨rfl,lengths z w,primitives z w _,congrArg _ (wires_eq z w),serialized z w⟩

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (cx : Address (Derive p) (addressWidth p)) (k : ℕ)
    (z : Packet p 1 1) (h : Tape p) (T : Table p)

local notation "R" => Joint.programs (one p) 1 1 (packet z) h T

theorem one_probe
    (x : Physical.Label p 1 (R).height) (y : Register p (width (packet z) (BitSparse.width p 1 ((one p).uniform.time 1) k + 1)+1))
    (hy : prepared (Assembly.gate h T
        (parse (width (packet z) (BitSparse.width p 1 ((one p).uniform.time 1) k + 1)) (Placement.tokens (ops (packet z) (BitSparse.width p 1 ((one p).uniform.time 1) k + 1)))).boot)
        ((layout cx 1 ((one p).uniform.time 1) k (packet z) (R).fits).label x) y ≠ 0) :
    y.2 (Fin.last _) = true ↔
      Control.Structural.test (packet z).1.candidate (R).tree (R).height (some 0) x :=
  first_probe cx k (one p) 1 1 (packet z) h T []
    (AddressSupport.one_output p _) x y hy

theorem one_price (w : ℕ) :
    (block (ops (packet z) w)).calls = 2 ∧
    (ops (packet z) w).length ≤ 25*(p.secBytes*8) + 48*A p + 123 ∧
    blockPhysical 2 (ops (packet z) w) ≤
      25*(p.secBytes*8) + 2*localRate (portWidth p) + 2*queryWork 2 (A p) + 48*A p + 120 := by
  refine ⟨calls _ _,(lengths _ _).trans ?_, (primitives _ _ _).trans ?_⟩
  · simp only [lengthBound,totalSize,PackedDetector.F,Nat.one_mul]
    omega
  · simp only [gateBound,totalSize,PackedDetector.F,Nat.one_mul]
    omega

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
