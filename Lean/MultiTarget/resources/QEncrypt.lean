import QGen

/-! # Reversible encryption from a supplied expansion row

The B register below is the public-key input itself. Public generator
requests and the three disjoint sampler slices populate the remaining
registers. Reverse the preparation after the two matrix writes. -/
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
  (raw : Row p .enc) (dst : Body p)

abbrev Inputs (p : Profile) := MatrixInputs p.d p.n
abbrev Banks (p : Profile) := Inputs p × Registers p.d × Body p

def zeros (d r c : ℕ) : Algebraic.Mat d r c := fun _ _ => 0

def cleared (pk : Pub p) : Inputs p :=
  ⟨zeros _ _ _, pk.B, zeros _ _ _, zeros _ _ _, zeros _ _ _, zeros _ _ _⟩

def load (x : Inputs p) : Inputs p :=
  ⟨genXor p base pk.seedA x.a, x.b,
    noiseXor p raw 0 8 p.n x.s, noiseXor p raw (8*p.n) 8 p.n x.e,
    noiseXor p raw (2*(8*p.n)) 8 8 x.f, encodeXor p m x.m⟩

theorem load_inv : Function.Involutive (load base pk m raw) := by
  intro x
  unfold load
  dsimp only
  rw [genXor_inv p base pk.seedA,noiseXor_inv,noiseXor_inv,noiseXor_inv,encodeXor_inv]

def prepare : Equiv.Perm (Banks p) :=
  ((load_inv base pk m raw).toPerm _).prodCongr (Equiv.refl _)

def encrypt : Equiv.Perm (Banks p) :=
  ((prepare base pk m raw).trans (matrixPerm p.d p.n)).trans (prepare base pk m raw)

def init (pk : Pub p) (dst : Body p) : Banks p := (cleared pk, blankRegs _, dst)

theorem encrypt_row :
    encrypt base pk m raw (init pk dst) =
      init pk (xorBody dst (Encryption.body p base pk m raw).val) := by
  change prepare base pk m raw
    (matrixPerm p.d p.n (load base pk m raw (cleared pk), blankRegs _, dst)) = _
  rw [matrixPerm_clean]
  simp only [prepare, Equiv.prodCongr_apply, Prod.map_apply, Function.Involutive.coe_toPerm,
    Equiv.refl_apply, load_inv base pk m raw (cleared pk)]
  simp only [load,cleared,Encryption.body,Encryption.generate_eq p base pk.seedA,
    Encryption.noise_eq,Encryption.encode_eq,Encryption.prod_eq,Encryption.plus_eq,init]
  simp only [genXor_eq p base pk.seedA,noiseXor_eq,encodeXor_eq]
  simp only [zeros,Words.zeroXor]

theorem encrypt_clean (T : Table p) (s : Seed p) :
    encrypt base pk m (T .enc s) (init pk dst) =
      init pk (xorBody dst ((pke p (primitives p base T)).encrypt pk m s)) := by
  rw [encrypt_row,Encryption.body_value]

def zeroBody (p : Profile) : Body p := ⟨fun _ _ => 0,fun _ _ => 0⟩

theorem xor_zero (x : Body p) : xorBody (zeroBody p) x = x := by
  unfold xorBody zeroBody xorMat
  simp only [Words.zeroXor]

theorem xor_cancel (x y : Body p) : xorBody (xorBody x y) y = x := by
  unfold xorBody xorMat
  simp only [Words.cancel]

theorem restore :
    encrypt base pk m raw (encrypt base pk m raw (init pk dst)) = init pk dst := by
  rw [encrypt_row,encrypt_row,xor_cancel]

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic
