import Mathlib.Data.ZMod.Defs
import IndexEncryption

/-! # Public-setup regression fixture

The model permits arbitrary public primitive records. These two test
doubles return constant bytes and have no intended cryptographic use.
The expansion stream is the same in both cases. A single first-row
coordinate in FrodoPKE encryption distinguishes the two specifications
regardless of the message and seed. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.Example
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open Figure5Matching.Resources.Indexed
open scoped Classical Fin.CommRing
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
set_option warn.classDefReducibility false

def byte (b : Bool) : UInt8 := if b then 1 else 0

def base (b : Bool) : Ietf.Primitives where
  aes128 _ _ := Vector.replicate _ (byte b)
  shake _ _ _ := Vector.replicate _ (byte b)

def table (p : Profile) : Table p := fun _ _ => Vector.replicate _ 0x50
def pub (p : Profile) : Pub p := ⟨Vector.replicate _ 0,fun _ _ => 0⟩
def msg (p : Profile) : Field p := Vector.replicate _ 0
def seed (p : Profile) : Seed p := Vector.replicate _ 0

def ct (p : Profile) :=
  (pke p (primitives p (base false) (table p))).encrypt (pub p) (msg p) (seed p)

theorem read_repeat (x : UInt8) (n i : ℕ) (hi : 2*i+1 < n) :
    Ietf.read16 (Vector.replicate n x) i = x.toNat + 256*x.toNat := by
  have h : 2*i < n := by omega
  simp [Ietf.read16,Ietf.byteAt,h,hi]

def coefficient (d : ℕ) (b : Bool) : Frodo.Algebraic.Residue d :=
  (BitVec.ofNat d ((byte b).toNat + 256*(byte b).toNat)).toFin

theorem generate (p : Profile) (b : Bool) (z : Ietf.Bytes 16) (i j : Fin p.n) :
    AlgebraicIetf.ofWords (Ietf.Gen p (base b) z) i j = coefficient p.d b := by
  have hs : 2*j.val+1 < 2*p.n := by omega
  have ha : 2*(j.val % 8)+1 < 16 := by omega
  cases hg : p.generator <;>
    simp [AlgebraicIetf.ofWords, Ietf.Gen, Ietf.genTable, hg, Ietf.asMatrix,Ietf.tabulate,
      Vector.get,base,coefficient]
  · erw [read_repeat (byte b) _ _ ha]
    simp
  · erw [read_repeat (byte b) _ _ hs]
    simp

theorem sample (p : Profile) (s : Seed p) (off : ℕ) (ho : off ≤ 8*p.n) (j : Fin p.n) :
    AlgebraicIetf.ofWords (Ietf.SampleMatrix p (table p .enc s) off p.d 8 p.n) 0 j =
      (1 : Frodo.Algebraic.Residue p.d) := by
  have h : 2*(off+j.val)+1 < 2*Fintype.card (AdaptiveNoise.slots p.n .enc) := by
    rw [(AdaptiveNoise.slot_counts p.n).2]
    omega
  simp only [AlgebraicIetf.ofWords, Ietf.SampleMatrix,table, Fin.val_zero,zero_mul,
    Nat.add_zero,read_repeat _ _ _ h]
  unfold Ietf.Sample Profile.thresholds Profile.d
  cases p.level <;> decide

theorem repeated (d n : ℕ) (v : Frodo.Algebraic.Residue d) :
    Fin.foldl n (fun (z : Frodo.Algebraic.Residue d) _ => z + v) 0 = (n : Frodo.Algebraic.Residue d) * v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    simp only [ih, Nat.cast_succ,add_mul,one_mul]

theorem first (p : Profile) (pk : Pub p) (m : Field p) (s : Seed p) (b : Bool) (j : Fin p.n) :
    ((pke p (primitives p (base b) (table p))).encrypt pk m s).B' 0 j =
      (p.n : Frodo.Algebraic.Residue p.d) * coefficient p.d b + 1 := by
  rw [← Encryption.body_value]
  simp only [Encryption.body,Encryption.generate_eq p (base b) pk.seedA,
    Encryption.noise_eq, Encryption.encode_eq, Encryption.prod_eq, Encryption.plus_eq]
  change Fin.foldl p.n (fun (z : Frodo.Algebraic.Residue p.d) i =>
    z + AlgebraicIetf.ofWords (Ietf.SampleMatrix p (table p .enc s) 0 p.d 8 p.n) 0 i *
      AlgebraicIetf.ofWords (Ietf.Gen p (base b) pk.seedA) i j) 0 +
      AlgebraicIetf.ofWords (Ietf.SampleMatrix p (table p .enc s) (8*p.n) p.d 8 p.n) 0 j = _
  simp only [generate p b pk.seedA, sample p s 0 (Nat.zero_le _),sample p s _ le_rfl,one_mul,repeated]

theorem separate (p : Profile) :
    (p.n : Frodo.Algebraic.Residue p.d) * coefficient p.d true + 1 ≠
      (p.n : Frodo.Algebraic.Residue p.d) * coefficient p.d false + 1 := by
  unfold Profile.n Profile.d
  cases p.level <;> decide

theorem different (p : Profile) (m : Field p) (s : Seed p) :
    (pke p (primitives p (base true) (table p))).encrypt (pub p) m s ≠ ct p := by
  intro g
  let j : Fin p.n := ⟨0,by unfold Profile.n; cases p.level <;> decide⟩
  have e := congrArg (fun x : Body p => x.B' 0 j) g
  simp only [ct,first] at e
  exact separate p e

end
end Frodo.Security.SeedOnly.UniformGate.Physical.Example
