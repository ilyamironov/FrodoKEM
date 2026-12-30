import IndexEncryptionOps

/-! # Matrix expansion at a public primitive interface

The public generator takes an AES-128 key and one block, or an 18-byte
SHAKE128 request for one row. Charge one call and one transfer per byte in
either direction. This interface excludes the internals of AES and SHAKE.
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
open Algebraic
variable {p : Profile} {d r n c : ℕ}

/-- One record per materialized array, with counters for external traffic. -/
structure Batch (α : Type) where
  val : α
  calls : ℕ
  sent : ℕ
  received : ℕ

def bank {α : Type} (n : ℕ) (f : Fin n → Batch α) : Batch (Vector α n) :=
  ⟨Vector.ofFn fun i => (f i).val, ∑ i, (f i).calls, ∑ i, (f i).sent,
    ∑ i, (f i).received⟩

theorem bank_eq {α : Type} (n : ℕ) (f : Fin n → α) (a b c : ℕ) :
    bank n (fun i => (⟨f i,a,b,c⟩ : Batch α)) =
      ⟨Vector.ofFn f, n*a, n*b, n*c⟩ := by
  simp [bank]

def genCalls (p : Profile) :=
  match p.generator with
  | .shake => p.n
  | .aes => p.n * (p.n/8)

def genSent (p : Profile) :=
  match p.generator with
  | .shake => p.n * 18
  | .aes => p.n * (p.n/8 * 32)

def genReceived (p : Profile) :=
  match p.generator with
  | .shake => p.n * (2*p.n)
  | .aes => p.n * (p.n/8 * 16)

theorem received_eq (p : Profile) : genReceived p = 2*p.n*p.n := by
  have h : p.n / 8 * 8 = p.n := by
    unfold Profile.n
    cases p.level <;> decide
  unfold genReceived
  cases p.generator
  · simp only
    calc
      _ = p.n * (p.n/8*8*2) := by ring
      _ = _ := by rw [h]; ring
  · simp only
    ring

/-- Decoding a word uses two loads, a shift, an addition and a truncation.
The table producer charges the final store. -/
def generate (p : Profile) (base : Ietf.Primitives) (s : Ietf.Bytes 16) :
    Batch (Mat p.d p.n p.n) × ℕ :=
  match p.generator with
  | .shake =>
    let rows := bank p.n fun i =>
      ⟨base.shake .shake128 (Ietf.le16 i.val ++ Ietf.octets s) (2*p.n),1,18,2*p.n⟩
    let a := tab p.n p.n (d := p.d) fun i j =>
      ((BitVec.ofNat p.d (Ietf.read16 (rows.val.get i) j.val)).toFin, 5)
    (⟨a.1,rows.calls,rows.sent,rows.received⟩,a.2)
  | .aes =>
    let blocks := bank p.n fun i => bank (p.n/8) fun j =>
      ⟨base.aes128 s (Ietf.aesCounter i.val (8*j.val)),1,32,16⟩
    let a := tab p.n p.n (d := p.d) fun i j =>
      let block := (blocks.val.get i).get ⟨j.val/8,Ietf.block_index p j⟩
      ((BitVec.ofNat p.d (Ietf.read16 block (j.val%8))).toFin, 5)
    (⟨a.1,blocks.calls,blocks.sent,blocks.received⟩,a.2)

theorem generate_eq (p : Profile) (base : Ietf.Primitives) (s : Ietf.Bytes 16) :
    generate p base s =
      (⟨AlgebraicIetf.ofWords (Ietf.Gen p base s), genCalls p, genSent p, genReceived p⟩,
        p.n * (p.n * 6)) := by
  cases hg : p.generator <;>
    simp [generate, hg, bank, genCalls, genSent, genReceived, tab,
      Ietf.Gen, Ietf.genTable, Ietf.tabulate] <;>
    congr 1 <;> funext i j <;> simp [AlgebraicIetf.ofWords, Ietf.asMatrix]

end Encryption
end
end Frodo.Security.Figure5Matching.Resources.Indexed
