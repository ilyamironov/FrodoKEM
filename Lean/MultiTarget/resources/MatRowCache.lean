import MatRow
import MatRowBank

/-! Caching the public rows needed for registered keys. The same port
can read any seed. Cache population needs no secret data and is
independent of the issuance order of challenges. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500
variable {p : Profile} {u : ℕ}
open Arithmetic QROM

def rows (A : Oracle p) : Rows (Ietf.Bytes 16) p.d p.n := A

def restricted (A : Oracle p) (pk : Fin u → Pub p) : Rows (Fin u) p.d p.n :=
  registered A pk

def populate (A : Oracle p) (pk : Fin u → Pub p) (price : ℕ) :=
  cache (rows A) (fun i => (pk i).seedA) price

def empty (p : Profile) (u : ℕ) : Bank u p.d p.n := fun _ _ _ => 0

theorem populate_clean (A : Oracle p) (pk : Fin u → Pub p) (price : ℕ) :
    (populate A pk price).perm ((),empty p u) = ((),registered A pk) :=
  cache_fill (rows A) (fun i => (pk i).seedA) price

theorem populate_uncompute (A : Oracle p) (pk : Fin u → Pub p) (price : ℕ)
    (z : Unit × Bank u p.d p.n) :
    (populate A pk price).perm ((populate A pk price).perm z) = z :=
  cache_involution (rows A) (fun i => (pk i).seedA) price z

theorem populate_cost (A : Oracle p) (pk : Fin u → Pub p) (price : ℕ) :
    (populate A pk price).gates = u*(p.n*price) ∧ (populate A pk price).aux ≤ 0 :=
  cache_cost _ _ _

theorem populate_calls (A : Oracle p) (pk : Fin u → Pub p) :
    (populate A pk 1).gates = u*p.n := by
  rw [(populate_cost _ _ _).1,Nat.mul_one]

def encodeCache (p : Profile) (u : ℕ) :
    (Fin u → Matrix p) ≃ Word (u*(p.n*(p.n*p.d))) :=
  bankCode u p.d p.n

theorem cached_encryption (T : Table p) (base : Ietf.Primitives)
    (pk : Fin u → Pub p) (price : ℕ) (i : Fin u) :
    encrypt (((populate (ofBase p base) pk price).perm ((),empty p u)).2 i) T (pk i) =
      (pke p (primitives p base T)).encrypt (pk i) := by
  rw [populate_clean]
  exact encrypt_ofBase T (pk i) base

variable {W : Type} [Fintype W]

theorem registered_amplitudes (A : Oracle p) (pk : Fin u → Pub p)
    (ψ : Ket (Location (Fin u) p.n) W (p.n*p.d))
    (i : Fin u) (j : Fin p.n) (z : Fin p.n → Algebraic.Residue p.d) (t : W) :
    gate (restricted A pk) W ψ ((i,j),rowCode p.d p.n z,t) =
      ψ ((i,j),rowCode p.d p.n (fun k => z k ^^^ A (pk i).seedA j k),t) :=
  amplitudes _ _ _ _ _ _

theorem registered_undo (A : Oracle p) (pk : Fin u → Pub p)
    (ψ : Ket (Location (Fin u) p.n) W (p.n*p.d)) :
    gate (restricted A pk) W (gate (restricted A pk) W ψ) = ψ :=
  gate_twice _ _

theorem shared_rows (A : Oracle p)
    (ψ : Ket (Location (Ietf.Bytes 16) p.n) W (p.n*p.d))
    (s : Ietf.Bytes 16) (j : Fin p.n) (z : Fin p.n → Algebraic.Residue p.d) (t : W) :
    gate (rows A) W ψ ((s,j),rowCode p.d p.n z,t) =
      ψ ((s,j),rowCode p.d p.n (fun k => z k ^^^ A s j k),t) :=
  amplitudes _ _ _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
