import QOracle

/-! # Encryption cost at the public primitive interface

Gate counts include cleanup. The scratch bound reserves separate
matrix, counter, sampler and comparison space. It excludes the public
primitive's own scratch and the read-only expansion port. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
set_option warn.classDefReducibility false
variable {p : Profile}
open Figure5Matching.Resources.Indexed
variable (base : Ietf.Primitives) (pk : Pub p) (m : Field p)
  (raw : Row p .enc) (q : ℕ)

open Threshold
/-- Read the counters of the actual component circuits. The second
preparation has the same cost because the circuit is reversed. -/
def loadWork (x : Inputs p) :=
  (MatrixGen.circuit p base pk.seedA q).gates +
  (noiseRun p raw 0 8 p.n x.s (clear _)).2.2 +
  (noiseRun p raw (8*p.n) 8 p.n x.e (clear _)).2.2 +
  (noiseRun p raw (2*(8*p.n)) 8 8 x.f (clear _)).2.2 +
  (encodeRun p m x.m (clear _)).2.2

theorem load_cost (x : Inputs p) : loadWork base pk m raw q x ≤ loadGates p q := by
  rw [loadWork,(genCost p base pk.seedA q).1,encodeRun_clean]
  have hs := noiseRun_bound p raw 0 8 p.n x.s
  have he := noiseRun_bound p raw (8*p.n) 8 p.n x.e
  have hf := noiseRun_bound p raw (2*(8*p.n)) 8 8 x.f
  dsimp only [loadGates]
  omega

def encryptWork (x : Inputs p) :=
  let y := load base pk m raw x
  loadWork base pk m raw q x + y.kernel.gates + loadWork base pk m raw q y

theorem encrypt_cost (x : Inputs p) :
    encryptWork base pk m raw q x ≤ encryptGates p q := by
  let y := load base pk m raw x
  have hx := load_cost base pk m raw q x
  have hy := load_cost base pk m raw q y
  change loadWork base pk m raw q x + y.kernel.gates + loadWork base pk m raw q y ≤ _
  rw [MatrixInputs.kernel,matrix_cost,encryptGates]
  omega

theorem encrypt_price :
    encryptGates p q = encryptGates p 0 + 4 * (p.n * MatrixGen.groups p) * q := by
  unfold encryptGates loadGates
  rw [genCalls_eq]
  ring

theorem comparison_price :
    compareGates p q = compareGates p 0 + 8 * (p.n * MatrixGen.groups p) * q := by
  unfold compareGates
  rw [encrypt_price (p := p) q]
  ring

/-- The profile family is finite. These are inequalities on its
specified dimensions, with no asymptotic extrapolation. -/
theorem profile_limits (p : Profile) :
    encryptGates p 0 ≤ 510*p.n^2*p.d^2 ∧
    100*encryptScratch p ≤ 104*p.n^2*p.d ∧
    compareGates p 0 ≤ 1021*p.n^2*p.d^2 ∧
    100*compareScratch p ≤ 107*p.n^2*p.d := by
  obtain ⟨l,v,g⟩ := p
  cases l <;> cases v <;> cases g <;> decide

theorem checked (T : Table p) (s : Seed p) (dst : Body p) :
    encrypt base pk m (T .enc s) (init pk dst) =
      init pk (xorBody dst ((pke p (primitives p base T)).encrypt pk m s)) ∧
    encryptWork base pk m (T .enc s) q (cleared pk) ≤
      510*p.n^2*p.d^2 + 4*(p.n * MatrixGen.groups p)*q ∧
    100*encryptScratch p ≤ 104*p.n^2*p.d :=
  ⟨encrypt_clean ..,(encrypt_cost ..).trans (by
    rw [encrypt_price]
    exact Nat.add_le_add_right (profile_limits p).1 _),(profile_limits p).2.1⟩

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic
