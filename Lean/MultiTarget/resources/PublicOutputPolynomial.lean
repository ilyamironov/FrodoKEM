import PublicGrowing

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Expr
def startupWidth := (port+span)+(port+2)+1
def tickCap := cap (selector (2*q)) sweep
def prepCap := cap detector ops
def addrCap := cap detector (78*costA)
def decisionCap := cap detector (78*costC)
def outputCap := cap startupWidth port + passes*(tickCap+tickCap) +
  rows*(prepCap+(addrCap+decisionCap))

theorem outputCap_eq (x : Input) (i : ℕ) : outputCap.eval x i = Envelope.bound x i := by
  change SynthReader.cap x.p ((port.eval x i + span.eval x i) +
      (port.eval x i + 2)+1) (port.eval x i) +
    passes.eval x i * (tickCap.eval x i + tickCap.eval x i) +
    rows.eval x i * (SynthReader.cap x.p (detector.eval x i) (ops.eval x i) +
      (SynthReader.cap x.p (detector.eval x i) (78*costA.eval x i) +
        SynthReader.cap x.p (detector.eval x i) (78*costC.eval x i))) = _
  rw [detector_eq,span_eq]
  rfl

/-! A scalar majorant for the multivariate expression. Variables have
degree one and literals degree zero. Using the sum of coefficients
allows one common upper bound for the public dimensions. -/
def degree : Expr → ℕ
  | .lit _ => 0
  | .add l r => max l.degree r.degree
  | .mul l r => l.degree+r.degree
  | _ => 1

def sumCoeffs : Expr → ℕ
  | .lit v => v
  | .add l r => l.sumCoeffs+r.sumCoeffs
  | .mul l r => l.sumCoeffs*r.sumCoeffs
  | _ => 1

variable (x : Input) (i m : ℕ)
structure Covers : Prop where
  pos : 1 ≤ m
  users : x.u i ≤ m
  caps : x.c i ≤ m
  work : x.w i ≤ m
  clock : x.q i ≤ m
  param : ∀ a : Param, a.value x.p ≤ m

theorem majorize (h : Covers x i m) (a : Expr) :
    a.eval x i ≤ a.sumCoeffs*m^a.degree := by
  induction a with
  | lit n => simp [eval,degree,sumCoeffs]
  | add l r hl hr =>
    simp only [degree,sumCoeffs,eval,Nat.add_mul]
    exact Nat.add_le_add
      (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (le_max_left _ _))))
      (hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (le_max_right _ _))))
  | mul l r hl hr =>
    simp only [degree,sumCoeffs,eval,pow_add]
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hl hr
  | param a => simpa only [eval,sumCoeffs,degree,pow_one,one_mul] using h.param a
  | u => simpa only [eval,sumCoeffs,degree,pow_one,one_mul] using h.users
  | c => simpa only [eval,sumCoeffs,degree,pow_one,one_mul] using h.caps
  | w => simpa only [eval,sumCoeffs,degree,pow_one,one_mul] using h.work
  | q => simpa only [eval,sumCoeffs,degree,pow_one,one_mul] using h.clock

theorem degree_output : outputCap.degree = 23 := by decide
theorem coefficient_output : outputCap.sumCoeffs = 771507843803455619250 := by decide

theorem bit_limit (h : Covers x i m) :
    Envelope.bound x i ≤ 771507843803455619250 * m^23 := by
  have le := majorize x i m h outputCap
  rw [outputCap_eq,degree_output,coefficient_output] at le
  exact le
end Expr

namespace Series
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time

theorem output_length (i m : ℕ) (z : Packet p (U i) (C i)) (h : Expr.Covers (ofFamily a sz) i m) :
    (packets a sz i (MatrixOracle.serial true z)).length ≤ 771507843803455619250 * m^23 :=
  (Envelope.generated a sz i z).trans (Expr.bit_limit _ _ _ h)
end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
