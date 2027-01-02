import MatRowCache
import QCompare

/-! Reversible encryption with the cached public matrix as a read-only
control. Only the noise registers and message encoding need preparation.
All work registers are reset even when the target contains a nonzero body. -/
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
open Arithmetic
variable (A : Matrix p) (pk : Pub p) (m : Field p)
  (raw : Row p .enc) (dst : Body p) (ct : Body p) (b : Bool)

def inputs : Inputs p :=
  ⟨A, pk.B, zeros _ _ _, zeros _ _ _, zeros _ _ _, zeros _ _ _⟩

def stage (x : Inputs p) : Inputs p :=
  ⟨x.a, x.b, noiseXor p raw 0 8 p.n x.s, noiseXor p raw (8*p.n) 8 p.n x.e,
    noiseXor p raw (2*(8*p.n)) 8 8 x.f, encodeXor p m x.m⟩

theorem stage_inv : Function.Involutive (stage m raw) := by
  intro x
  simp only [stage,noiseXor_inv,encodeXor_inv]

def setup : Equiv.Perm (Banks p) :=
  ((stage_inv m raw).toPerm _).prodCongr (Equiv.refl _)

def circuit : Equiv.Perm (Banks p) :=
  ((setup m raw).trans (matrixPerm p.d p.n)).trans (setup m raw)

def initial : Banks p := (inputs A pk, blankRegs _, dst)

theorem circuit_row :
    circuit m raw (initial A pk dst) = initial A pk (xorBody dst (fromRow A pk m raw)) := by
  change setup m raw
    (matrixPerm p.d p.n (stage m raw (inputs A pk), blankRegs _, dst)) = _
  rw [matrixPerm_clean]
  simp only [setup, Equiv.prodCongr_apply, Prod.map_apply, Function.Involutive.coe_toPerm,
    Equiv.refl_apply, stage_inv m raw (inputs A pk)]
  simp only [stage,initial,inputs,fromRow,noiseXor_eq,encodeXor_eq,zeros,Words.zeroXor]

theorem restore :
    circuit m raw (circuit m raw (initial A pk dst)) = initial A pk dst := by
  rw [circuit_row,circuit_row,xor_cancel]

def compareRun (x : Banks p) : Banks p × Bool :=
  let y := circuit m raw x
  (circuit m raw y,same p ct y.2.2 b)

def compare := (compareRun m raw ct b (initial A pk (zeroBody p))).2

theorem compare_clean :
    compareRun m raw ct b (initial A pk (zeroBody p)) =
      (initial A pk (zeroBody p), b ^^ decide (ct = fromRow A pk m raw)) := by
  rw [compareRun,restore,circuit_row,xor_zero,same_eq]
  rfl

variable (T : Table p) (s : Seed p) (base : Ietf.Primitives) (keys : Fin u → Pub p) (i : Fin u)

theorem circuit_clean :
    circuit m (T .enc s) (initial (registered (ofBase p base) keys i) (keys i) dst) =
      initial (registered (ofBase p base) keys i) (keys i)
        (xorBody dst ((pke p (primitives p base T)).encrypt (keys i) m s)) := by
  rw [circuit_row,← encrypt_ofBase]
  rfl

theorem compare_eq :
    compare (registered (ofBase p base) keys i) (keys i) m (T .enc s) ct b =
      (b ^^ decide (ct = (pke p (primitives p base T)).encrypt (keys i) m s)) := by
  rw [compare,compare_clean,← encrypt_ofBase]
  rfl

end Cached
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
