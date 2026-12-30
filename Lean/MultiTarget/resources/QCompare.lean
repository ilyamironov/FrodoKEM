import QEncrypt
import QBodyBits

/-! # Reversible comparison with an encrypted body
The output wire is arbitrary. The temporary ciphertext is zero on
entry and restored on exit. The expansion row remains live throughout.
-/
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
  (raw : Row p .enc) (ct : Body p) (b : Bool)

def compareRun (x : Banks p) : Banks p × Bool :=
  let y := encrypt base pk m raw x
  (encrypt base pk m raw y,same p ct y.2.2 b)

def compareRow := (compareRun base pk m raw ct b (init pk (zeroBody p))).2

theorem compare_clean :
    compareRun base pk m raw ct b (init pk (zeroBody p)) =
      (init pk (zeroBody p), b ^^ decide (ct = (Encryption.body p base pk m raw).val)) := by
  rw [compareRun, restore, encrypt_row, xor_zero,same_eq]
  rfl

theorem compareRow_eq (T : Table p) (s : Seed p) :
    compareRow base pk m (T .enc s) ct b =
      (b ^^ decide (ct = (pke p (primitives p base T)).encrypt pk m s)) := by
  rw [compareRow,compare_clean,Encryption.body_value]

/-- q is the gate cost of one reversible block or row request. -/
def loadGates (p : Profile) (q : ℕ) :=
  genGates p + genCalls p*q + 2*noiseGates p 8 p.n + noiseGates p 8 8 + encodeGates p

def encryptGates (p : Profile) (q : ℕ) :=
  2*loadGates p q + matrixGates p.d p.n

def encryptScratch (p : Profile) :=
  (p.n*p.n + 16*p.n + 128)*p.d + matrixScratch p.d +
    genScratch p + noiseScratch p + encodeScratch p

def compareGates (p : Profile) (q : ℕ) := 2*encryptGates p q + sameGates p

def compareScratch (p : Profile) := encryptScratch p + bodyBits p + sameScratch p

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic
