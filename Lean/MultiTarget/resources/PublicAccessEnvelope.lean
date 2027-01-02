import PublicDirectoryAccess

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
namespace Series
open SynthReader.Selector (Phase)

namespace Access

/-- Directory access depends only on the source clock and the output bit
bound, so these costs remain polynomial when the profile also varies. -/
def time (q b : ℕ) :=
  let n := (keys q).length
  n * width q + n * one q n b

def space (q b : ℕ) :=
  let n := (keys q).length
  2*(n*width q + b + b) + 3*n + width q

theorem poly {Q B : ℕ → ℕ} (hq : Poly Q) (hb : Poly B) :
    (Poly fun i => time (Q i) (B i)) ∧ (Poly fun i => space (Q i) (B i)) := by
  have oneP := Poly.const 1
  have twoP := Poly.const 2
  have threeP := Poly.const 3
  have count := (oneP.add ((hq.add hq).add (hq.add hq))).mul ((Poly.const 4).mul hq)
  have n : Poly (fun i => (keys (Q i)).length) := by
    simp only [keys_length]
    exact (oneP.add (twoP.mul count)).add (threeP.mul ((hq.add hq).add oneP))
  have w : Poly (fun i => width (Q i)) :=
    ((Poly.const 6).mul hq).add (Poly.const 8)
  have cost := (oneP.add (((Poly.const 16).mul (w.add oneP)).mul n)).add ((Poly.const 4).mul hb)
  exact ⟨(n.mul w).add (n.mul cost),((twoP.mul (((n.mul w).add hb).add hb)).add (threeP.mul n)).add w⟩

end Access

variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]

theorem access_time_eq (i : ℕ) :
    Access.time (a.uniform.time i) (bitBound a sz i) = accessTime a sz i := rfl

theorem access_space_eq (i : ℕ) :
    Access.space (a.uniform.time i) (bitBound a sz i) = accessSpace a sz i := rfl

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
