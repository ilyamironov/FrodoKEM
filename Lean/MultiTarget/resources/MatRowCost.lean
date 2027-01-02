import MatRowEncrypt

/-! Cost of the encryption and comparison blocks after populating the bank.
The public matrix and the public key are controls, so there is no further
generator work. Scratch excludes controls and the output register. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500
variable {p : Profile} {u : ℕ}
namespace Cached
open Arithmetic Arithmetic.Threshold
variable (m : Field p) (raw : Row p .enc) (ct : Body p) (b : Bool)

def stageBound (p : Profile) :=
  2*noiseGates p 8 p.n + noiseGates p 8 8 + encodeGates p

def encryptBound (p : Profile) := 2*stageBound p + matrixGates p.d p.n

def compareBound (p : Profile) := 2*encryptBound p + sameGates p

def encryptAux (p : Profile) :=
  (16*p.n + 128)*p.d + matrixScratch p.d + noiseScratch p + encodeScratch p

def compareAux (p : Profile) := encryptAux p + bodyBits p + sameScratch p

def stageWork (x : Inputs p) :=
  (noiseRun p raw 0 8 p.n x.s (clear _)).2.2 +
  (noiseRun p raw (8*p.n) 8 p.n x.e (clear _)).2.2 +
  (noiseRun p raw (2*(8*p.n)) 8 8 x.f (clear _)).2.2 +
  (encodeRun p m x.m (clear _)).2.2

theorem stage_cost (x : Inputs p) : stageWork m raw x ≤ stageBound p := by
  rw [stageWork,encodeRun_clean]
  have hs := noiseRun_bound p raw 0 8 p.n x.s
  have he := noiseRun_bound p raw (8*p.n) 8 p.n x.e
  have hf := noiseRun_bound p raw (2*(8*p.n)) 8 8 x.f
  dsimp only [stageBound]
  omega

def encryptWork (x : Inputs p) :=
  let y := stage m raw x
  stageWork m raw x + y.kernel.gates + stageWork m raw y

theorem encrypt_cost (x : Inputs p) : encryptWork m raw x ≤ encryptBound p := by
  let y := stage m raw x
  have hx := stage_cost m raw x
  have hy := stage_cost m raw y
  change stageWork m raw x + y.kernel.gates + stageWork m raw y ≤ _
  rw [MatrixInputs.kernel,matrix_cost,encryptBound]
  omega

def compareWork (x : Banks p) :=
  let y := circuit m raw x
  encryptWork m raw x.1 + encryptWork m raw y.1 + (sameRun p ct y.2.2 b).2.2.2.2

theorem compare_cost (x : Banks p) : compareWork m raw ct b x ≤ compareBound p := by
  simp only [compareWork,compareBound,two_mul,same_clean]
  exact Nat.add_le_add_right (Nat.add_le_add (encrypt_cost ..) (encrypt_cost ..)) _

theorem profile_limits (p : Profile) :
    encryptBound p ≤ 510*p.n^2*p.d^2 ∧ encryptAux p ≤ 17*p.n*p.d ∧
    compareBound p ≤ 1021*p.n^2*p.d^2 ∧ compareAux p ≤ 33*p.n*p.d := by
  obtain ⟨l,v,g⟩ := p
  cases l <;> cases v <;> cases g <;> decide

theorem checked (T : Table p) (s : Seed p) (base : Ietf.Primitives)
    (keys : Fin u → Pub p) (i : Fin u) :
    let A := registered (ofBase p base) keys i
    let start := initial A (keys i) (zeroBody p)
    compareRun m (T .enc s) ct b start =
      (start,b ^^ decide (ct = (pke p (primitives p base T)).encrypt (keys i) m s)) ∧
    compareWork m (T .enc s) ct b start ≤ 1021*p.n^2*p.d^2 ∧
    compareAux p ≤ 33*p.n*p.d := by
  intro A start
  refine ⟨?_,(compare_cost ..).trans (profile_limits p).2.2.1,(profile_limits p).2.2.2⟩
  rw [show start = initial A (keys i) (zeroBody p) from rfl,compare_clean,← encrypt_ofBase]
  rfl

end Cached
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
