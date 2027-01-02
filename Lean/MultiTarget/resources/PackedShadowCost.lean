import PackedShadowRun

/-! Price the query expansions as well as every reversible gate and every
serialized operand. The work width includes the copied source header. -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

open StructPort.Route
variable (z : Packet p u c)

def wires (p : Profile) (u c w : ℕ) :=
  (portWidth p + w) + (u*(p.secBytes*8) + (totalSize p u c + 1)) + 1

theorem wires_eq (w : ℕ) : width z w + 1 = wires p u c w := by
  unfold width tmp
  rw [total_nodes]
  rfl

def lengthBound (p : Profile) (u c : ℕ) :=
  u * (p.secBytes * 8 + 8) + (6 * totalSize p u c + 1)

def gateBound (p : Profile) (u c d : ℕ) :=
  u * (p.secBytes * 8 + (2*localRate (portWidth p) + 4) + 2*queryWork d (A p)) +
    6 * totalSize p u c + 2

def tokenBound (p : Profile) (u c w : ℕ) :=
  (3*wires p u c w+6)*(lengthBound p u c+1)*(23+2*portWidth p)

theorem compute_bound (w d : ℕ) :
    (compute z w).length ≤ 6*totalSize p u c+1 ∧
    blockPhysical d (compute z w) ≤ 6*totalSize p u c+2 := by
  have len := (total z w).device.length (place z w) (Header p)
  rw [Bennett.Formula.device_gates,total_nodes] at len
  rw [compute,List.length_map,Structural.Control.physical_eq,price_eq ((total z w).device.plain (place z w) _)]
  exact ⟨len,Nat.succ_le_succ len⟩

theorem lengths (w : ℕ) : (ops z w).length ≤ lengthBound p u c := by
  rw [ops,List.length_append,pre,BitSparse.Project.onBank,Placement.length_lift,
    BitRecord.Reply.Digest.Rows.size]
  exact Nat.add_le_add_left (compute_bound z w 0).1 _

theorem primitives (w d : ℕ) :
    blockPhysical d (ops z w) ≤ gateBound p u c d := by
  have first : blockPhysical d (pre z w) ≤
      u * (p.secBytes * 8 + (2*localRate (portWidth p) + 4) + 2*queryWork d (A p)) + 1 := by
    rw [pre,BitSparse.Project.onBank,Placement.physical_lift]
    exact BitRecord.Reply.Digest.Rows.price _ _ _
  have second := (compute_bound z w d).2
  simp only [gateBound,ops,blockPhysical,List.map_append,List.sum_append] at first second ⊢
  omega

theorem serialized (w : ℕ) :
    (Demand.Binary.encode (Placement.tokens (ops z w))).length ≤ tokenBound p u c w := by
  rw [Demand.Binary.encoded_size,tokenBound,← wires_eq z w]
  apply Nat.mul_le_mul_right
  refine (Placement.tokens_le _).trans ?_
  exact Nat.mul_le_mul (show 3*width z w+6 ≤ 3*(width z w+1)+6 by omega) (Nat.succ_le_succ (lengths z w))

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
