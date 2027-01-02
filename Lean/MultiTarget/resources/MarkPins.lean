import MarkLogic
import MarkWord

/-! Input pins are plain operand bits. There is no precomputed hit,
owner index, sampled coefficient, matrix product or ciphertext equality. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_eval any_size both either eqBit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open RowCheck (unpack tags tagWidth)

/-- The 16-bit noise inputs are indexed by sample number. The last three
groups of raw inputs are just different views of the same oracle reply. -/
inductive Pin (p : Profile)
  | hot
  | request (i : Fin (tagWidth p))
  | stored (i : Fin (tagWidth p))
  | digest (i : Fin (8*p.secBytes))
  | rowDigest (i : Fin (8*p.secBytes))
  | matrix (i j : Fin p.n) (k : Fin p.d)
  | key (i : Fin p.n) (j : Fin 8) (k : Fin p.d)
  | left (i : Fin 8) (j : Fin p.n) (k : Fin p.d)
  | right (i j : Fin 8) (k : Fin p.d)
  | chunk (i j : Fin 8) (k : Fin p.b)
  | noise (i : Fin (2*(8*p.n)+64)) (k : Fin 16)
  deriving Fintype

instance pinRank (p : Profile) : Rank (Pin p) :=
  Rank.transport (Pin.proxyTypeEquiv p)

variable {p : Profile}
def raw (r : Input p) (i : ℕ) :=
  BitVec.ofNat 16 (Ietf.read16 (Arithmetic.response p r.reply) i)

def pins (r : Input p) : Pin p → Bool
  | .hot => r.hot
  | .request k => tags p (true,true,r.digest,r.salt) k
  | .stored k => tags p (unpack p r.slot).1 k
  | .digest k => bytes _ r.digest k
  | .rowDigest k => bytes _ (unpack p r.slot).1.2.2.1 k
  | .matrix i j k => (BitVec.ofFin (r.matrix i j)).getLsbD k.val
  | .key i j k => (BitVec.ofFin (r.key.B i j)).getLsbD k.val
  | .left i j k => (BitVec.ofFin (r.ct.B' i j)).getLsbD k.val
  | .right i j k => (BitVec.ofFin (r.ct.C i j)).getLsbD k.val
  | .chunk i j k => (Ietf.messageChunk p (unpack p r.slot).2.1 (Ietf.cellIndex i j)).getLsbD k.val
  | .noise i k => (raw r i.val).getLsbD k.val

def equalPins {n : ℕ} (a b : Fin n → Pin p) : Expr (Pin p) :=
  eqBit (anyOf fun i => Expr.lut (fun u v _ => u ^^ v) (.var (a i)) (.var (b i))
    (.bit false)) false

theorem equalPins_iff {n : ℕ} (r : Input p) (a b : Fin n → Pin p) :
    (equalPins a b).eval (pins r) = true ↔ (fun i => pins r (a i)) = fun i => pins r (b i) := by
  simp only [equalPins,eqBit,Expr.eval,decide_eq_true_eq,← Bool.not_eq_true,
    any_eval,not_exists,funext_iff]
  apply forall_congr'; intro i; cases pins r (a i) <;> cases pins r (b i) <;> decide

def asked (p : Profile) : Expr (Pin p) := both (.var .hot) (equalPins .stored .request)
def matchesDigest (p : Profile) : Expr (Pin p) := equalPins .digest .rowDigest

theorem asked_iff (r : Input p) : (asked p).eval (pins r) = true ↔ chosen r = true := by
  rw [asked,both,Expr.eval,Bool.and_eq_true,equalPins_iff,chosen,Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

theorem matchesDigest_iff (r : Input p) :
    (matchesDigest p).eval (pins r) = true ↔ same r = true := by
  rw [matchesDigest,equalPins_iff,same,decide_eq_true_eq]
  exact (bytes _).injective.eq_iff

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
