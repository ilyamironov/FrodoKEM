import IndexEncryptionGen

/-! # Encryption used when populating the classical match index

One shared expansion request reads the tagged row. All other external
requests go to the public matrix generator of the fixed base. The storage
bound is a static layout in bits. Matrices are dense, with no reuse even
when a temporary becomes dead. Cost counters are proof instrumentation.
-/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 6500
namespace Encryption
variable {p : Profile} {d r n c : ℕ}

def expansionBytes (p : Profile) := 2*(2*(8*p.n)+64)

theorem expansionBytes_eq (p : Profile) :
    expansionBytes p = 2 * Fintype.card (AdaptiveNoise.slots p.n .enc) := by
  rw [(AdaptiveNoise.slot_counts p.n).2]
  unfold expansionBytes
  ring

/-- Inputs, threshold literals, request buffers, responses and sixteen
32-bit scalar registers. The public generator reuses a 32-byte request
buffer. The expansion request includes the tag byte. -/
def fixedBits (p : Profile) (raw gen : ℕ) :=
  p.n * 8 * p.d + 8*(16 + p.secBytes + p.seedSEBytes + 32 + (1+p.seedSEBytes) +
    raw + gen) + 16*p.thresholds.length + 16*32

/-- Allocation for the two large samples, small sample, encoded message,
two products and three sums. -/
def arrayBits (p : Profile) :=
  p.n*p.n*p.d + 8*p.n*p.d + 8*p.n*p.d + 8*8*p.d + 8*8*p.d +
  8*p.n*p.d + 8*8*p.d + 8*p.n*p.d + 8*8*p.d + 8*8*p.d

def bits {d r c : ℕ} (_ : Algebraic.Mat d r c) := r*c*d

structure Result (p : Profile) where
  val : Body p
  work : ℕ
  space : ℕ

def body (p : Profile) (base : Ietf.Primitives) (pk : Pub p) (m : Field p)
    {len : ℕ} (raw : Ietf.Bytes len) : Result p :=
  let a := generate p base pk.seedA
  let s := noise p raw 0 8 p.n
  let e := noise p raw (8*p.n) 8 p.n
  let f := noise p raw (2*(8*p.n)) 8 8
  let msg := encode p m
  let sa := prod s.1 a.1.val
  let sb := prod s.1 pk.B
  let b := plus sa.1 e.1
  let v := plus sb.1 f.1
  let c := plus v.1 msg.1
  ⟨⟨b.1,c.1⟩,
    a.1.calls + a.1.sent + a.1.received + a.2 +
      s.2 + e.2 + f.2 + msg.2 + sa.2 + sb.2 + b.2 + v.2 + c.2,
    fixedBits p len a.1.received +
      (bits a.1.val + bits s.1 + bits e.1 + bits f.1 + bits msg.1 +
       bits sa.1 + bits sb.1 + bits b.1 + bits v.1 + bits c.1)⟩

def localTime (p : Profile) :=
  let k := 3*p.thresholds.length + 10
  genCalls p + genSent p + genReceived p + p.n*(p.n*6) +
    8*(p.n*k) + 8*(p.n*k) + 8*(8*k) + 8*(8*(3*p.b+2)) +
    8*(p.n*(4*p.n+1)) + 8*(8*(4*p.n+1)) + 8*(p.n*4) + 8*(8*4) + 8*(8*4)

end Encryption
open Encryption

/-- One tagged lookup plus the bytes moved and the counted local stages. -/
def encTime (p : Profile) :=
  1 + (1+p.seedSEBytes) + expansionBytes p + localTime p

def encSpace (p : Profile) :=
  fixedBits p (expansionBytes p) (genReceived p) + arrayBits p

namespace Encryption

variable {p : Profile} (base : Ietf.Primitives) (pk : Pub p) (m : Field p)
  (s : Seed p) (T : Table p)

theorem body_work {len : ℕ} (raw : Ietf.Bytes len) :
    (body p base pk m raw).work = localTime p := by
  simp only [body, generate_eq p base pk.seedA, noise_eq, encode_eq, prod_eq, plus_eq, localTime]

theorem body_space {len : ℕ} (raw : Ietf.Bytes len) :
    (body p base pk m raw).space = fixedBits p len (genReceived p) + arrayBits p := by
  simp only [body, bits, generate_eq p base pk.seedA, arrayBits]

theorem body_value :
    (body p base pk m (T .enc s)).val = (pke p (primitives p base T)).encrypt pk m s := by
  rw [← shake_row p base T .enc s]
  have align (len : ℕ) (h : len = 2 * Fintype.card (AdaptiveNoise.slots p.n .enc)) :
      (body p base pk m ((primitives p base T).shake p.xof
        (AdaptiveNoise.address (.enc,s)) (2 * Fintype.card (AdaptiveNoise.slots p.n .enc)))).val =
      (body p base pk m ((primitives p base T).shake p.xof
        (0x96 :: Ietf.octets s) len)).val := by
    subst len
    rfl
  rw [align _ (expansionBytes_eq p)]
  change _ = Algebraic.encrypt (AlgebraicIetf.ops p (primitives p base T)) pk m s
  simp only [body, generate_eq p base pk.seedA, noise_eq, encode_eq, prod_eq, plus_eq, Algebraic.encrypt,
    AlgebraicIetf.ops, AlgebraicIetf.encNoise, Figure5Expansion.matrix p base T pk.seedA, expansionBytes]

def service : Shared.Program p (Result p) :=
  .ask (.inr s) fun v => .done (body p base pk m (Shared.Program.buffer v).2)

theorem checked :
    let x := Shared.Program.run T (service base pk m s)
    x.val = (pke p (primitives p base T)).encrypt pk m s ∧
    Shared.Program.charge T 1 0 (service base pk m s) = 1 ∧
    1 + (1 + p.seedSEBytes) + expansionBytes p + x.work = encTime p ∧
    x.space = encSpace p := by
  refine ⟨body_value base pk m s T, rfl, ?_, ?_⟩
  · change _ + (body p base pk m (T .enc s)).work = _
    rw [body_work]
    rfl
  · change (body p base pk m (T .enc s)).space = _
    rw [body_space, encSpace, expansionBytes_eq]

theorem refines :
    (Shared.Program.run T (service base pk m s)).val =
      Shared.Program.run T (Shared.Program.encryption base pk m s) := by
  rw [Shared.Program.encryption_eq]
  exact (checked base pk m s T).1

/-- Translate the measured work of a local stage into the shared program
accounting interface. Each unit of work contributes one local step. -/
def stage {p : Profile} (out : Body p) : ℕ → Shared.Program p (Body p)
  | 0 => .done out
  | n+1 => .step (stage out n)

theorem stage_eq (out : Body p) (n : ℕ) :
    Shared.Program.run T (stage out n) = out ∧
    Shared.Program.charge T 1 1 (stage out n) = n ∧
    Shared.Program.charge T 1 0 (stage out n) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    refine ⟨ih.1, ?_, ?_⟩
    · simp only [stage, Shared.Program.charge, ih.2.1]
    · simp only [stage, Shared.Program.charge, ih.2.2]

theorem stage_bound (out : Body p) (n : ℕ) :
    Shared.Program.Within (stage out n) 0 n := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact .step ih

def metered : Shared.Program p (Body p) :=
  .ask (.inr s) fun v =>
    let x := body p base pk m (Shared.Program.buffer v).2
    stage x.val ((1+p.seedSEBytes) + expansionBytes p + x.work)

theorem metered_bound :
    Shared.Program.Within (metered base pk m s) 1 (encTime p - 1) := by
  refine Shared.Program.Within.ask _ _ (fun v => ?_)
  dsimp only
  rw [body_work]
  have he : encTime p - 1 = (1+p.seedSEBytes) + expansionBytes p + localTime p := by
    unfold encTime
    omega
  rw [he]
  exact stage_bound _ _

theorem metered_eq :
    Shared.Program.run T (metered base pk m s) =
      (pke p (primitives p base T)).encrypt pk m s ∧
    Shared.Program.charge T 1 0 (metered base pk m s) = 1 ∧
    Shared.Program.charge T 1 1 (metered base pk m s) = encTime p := by
  have hr (out : Body p) (n : ℕ) := (stage_eq T out n).1
  have hq (out : Body p) (n : ℕ) := (stage_eq T out n).2.2
  have hl (out : Body p) (n : ℕ) := (stage_eq T out n).2.1
  simp only [metered, Shared.Program.run, Shared.Program.charge, Shared.read,
    Shared.Program.buffer, hr, hq, hl, body_value, body_work, encTime]
  ac_rfl


theorem quadratic (p : Profile) :
    encTime p ≤ 50*p.n^2 ∧ encSpace p ≤ 40*p.n^2 := by
  obtain ⟨l,v,g⟩ := p
  cases l <;> cases v <;> cases g <;>
    simp only [encTime, encSpace, localTime, fixedBits, arrayBits, expansionBytes,
      genCalls, genSent, genReceived, Profile.n, Profile.secBytes, Profile.seedSEBytes,
      Profile.b, Profile.d, Profile.thresholds] <;> decide

/-- The two variable-length requests are charged at their actual lengths.
AES takes two inputs of statically fixed length 16. -/
theorem request_bytes (i : Fin p.n) (seed : Ietf.Bytes 16) :
    (Ietf.le16 i.val ++ Ietf.octets seed).length = 18 ∧
    (AdaptiveNoise.address (.enc,s)).length = 1 + p.seedSEBytes := by
  change _ ∧ (0x96 :: Ietf.octets s).length = _
  simp [Ietf.octets, Ietf.le16, Nat.add_comm]

/-- Bit offsets and loop sizes fit in the reserved word width. -/
theorem layout_widths (p : Profile) :
    encSpace p < 2^32 ∧ encTime p < 2^32 ∧ p.n < 2^16 ∧ p.d ≤ 16 ∧
      (∀ t ∈ p.thresholds, t < 2^16) := by
  have h : p.n ≤ 1344 ∧ p.d ≤ 16 ∧ (∀ t ∈ p.thresholds, t < 2^16) := by
    unfold Profile.n Profile.d Profile.thresholds
    cases p.level <;> norm_num
  have hh := Nat.mul_le_mul h.1 h.1
  have b := quadratic p
  rw [sq] at b
  exact ⟨by omega, by omega, by omega, h.2⟩

/-- The largest unreduced product and sum fit before reduction. -/
theorem scalar_width (x y : Algebraic.Residue p.d) :
    x.val * y.val < 2^32 ∧ x.val + y.val < 2^32 := by
  have hd := Nat.pow_le_pow_right (by decide : 0 < 2) (layout_widths p).2.2.2.1
  have hx : x.val ≤ 65535 := by have := x.isLt; omega
  have hy : y.val ≤ 65535 := by have := y.isLt; omega
  have := Nat.mul_le_mul hx hy
  omega

end Encryption
end
end Frodo.Security.Figure5Matching.Resources.Indexed
