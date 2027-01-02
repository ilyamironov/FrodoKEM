import MonitorLegacy

/-! Explicit prices of the executed program produced by the restricted
printer. The two calls on each address pay for loading and cleanup. The
matrix port is called once per registered row, outside the amplification
loop. These primitive costs form part of the full time bound. -/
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

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

namespace Restricted
open Figure5LimitedEncoding (bits)

/-- Charges from the real binary parser. Private and shared gate prices
can be varied independently. -/
theorem weighted (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) (x y : ℕ) :
    ((binary a sz).code (probes a i) i A v).program.weighted x y 0 =
      2*BitContract.privateCount p * x + 2*2^(8*p.seedSEBytes+1) * y := by
  let z := (v,MatrixOracle.registered A v.keys)
  have h := (sweep_weight _ (body a sz i z) (probes a i) (Routed.depth a i) x y).trans
    (init_weight (p:=p) (innerWidth p (W i) (a.uniform.time i) ((full p).room a sz i)) x y)
  rw [MatrixOracle.Circuit.privateReads,MatrixOracle.Circuit.expansionReads,
    BitContract.private_count,BitContract.shared_count] at h
  rw [Streamed.Target.code,Streamed.Target.build_eq]
  exact h

def primitiveBound (l : ℕ → ℕ) (i : ℕ) :=
  U i*p.n*(2*(128+p.n)+1) + (2*2^l i-1) *
    (2*BitContract.privateCount p * queryWork ((binary a sz).bound i (l i)) (bits p) +
      2*2^(8*p.seedSEBytes+1))

/-- The private evaluator is charged at the physical reversible Horner
price for this execution's complete coefficient bank. A shared XOR is one
external call. The `2*j+1` passes include the adjoints. -/
theorem primitive_cost (l : ℕ → ℕ) (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i))
    (j : Fin (2^l i)) :
    let m := binary a sz
    let hash := (Op.privateHash (p:=p) (w:=width a sz i+1)).physical (m.bound i (l i))
    (Port.fill A v.keys).gates +
      (2*j.val+1) * ((m.code (probes a i) i A v).program.weighted hash 1 0) ≤
        primitiveBound a sz l i := by
  intro m hash
  have hx : hash ≤ queryWork (m.bound i (l i)) (bits p) := hash_cost p _
  have hj : 2*j.val+1 ≤ 2*2^l i-1 := by have := j.isLt; omega
  rw [(Port.fill_cost A v.keys).1,weighted, Nat.mul_one]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul hj
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _))

theorem primitive_poly (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    Poly (primitiveBound a sz l) := by
  have repeats := ((Poly.const 2).mul h).sub (g:=fun _ => 1)
  have bank : Poly (fun i => (binary a sz).bound i (l i)) :=
    repeats.mul (binary a sz).pass_poly
  have hash := (finite_coins bank (Poly.const (bits p))).1
  exact (((sz.polynomial.1.mul (Poly.const p.n)).mul (Poly.const _))).add
    (repeats.mul (((Poly.const _).mul hash).add (Poly.const _)))

theorem bit_count (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    let m := binary a sz
    let stride := 23+2*portWidth p
    (m.raw i A v).length = (Routed.words a (blocks a sz) i (m.packet i A v)).length * stride ∧
    (m.raw i A v).length ≤ (monitor a sz).uniform.time i * stride := by
  intro m stride
  rw [Streamed.Target.raw_eq,Demand.Binary.encoded_size]
  exact ⟨rfl,Nat.mul_le_mul_right _ (m.fit i (m.packet i A v))⟩

/-- Improving the opcode reader cannot remove the lower bound from the
exhaustive bank while retaining the same output. -/
theorem printer_floor (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    (Demand.Binary.stride p+1) * (2*BitContract.privateCount p) ≤
      10*(binary a sz).output.time i + (Demand.Binary.stride p+1)*7 := by
  have bound := (binary a sz).calls (probes a i) i A v
  rw [Program.weighted_calls,weighted,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at bound
  have le := Nat.mul_le_mul_left (Demand.Binary.stride p+1) bound
  rw [UniformGate.pass,Nat.mul_add,Nat.mul_left_comm _ 10] at le
  exact le

end Restricted
end
end Frodo.Security.SeedOnly.UniformGate.Wide
