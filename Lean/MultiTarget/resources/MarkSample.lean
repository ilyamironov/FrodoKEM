import MarkPins

/-! Row-major 16-bit sample routing and the fixed-profile sample and
message maps. Each decision tree sees one word, never a whole row. -/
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
variable {p : Profile}
local notation "B" => Word.Bus (Pin p) p.d
local notation "N" => 2*(8*p.n)+64
local notation "coeff" => Fin (2^p.d)

def sample (p : Profile) (z : Fin (2^16)) : Fin (2^p.d) :=
  (BitVec.ofInt p.d (Ietf.Sample p (BitVec.ofFin z))).toFin

def noise (m : Fin N) : B :=
  Word.lookup (sample p) (fun k => .var (.noise m k))

def message (i j : Fin 8) : B :=
  Word.lookup (d:=p.b) (fun z => (Ietf.ec p (BitVec.ofFin z)).toFin)
    (fun k => .var (.chunk i j k))

def index (i : Fin 8) (j : Fin p.n) (b : Bool) : Fin N :=
  ⟨(if b then 8*p.n else 0) + i.val*p.n+j.val,by
    have h := Nat.mul_le_mul_right p.n (show i.val ≤ 7 by omega)
    split <;> omega⟩

def tailIndex (p : Profile) (i j : Fin 8) : Fin (2*(8*p.n)+64) :=
  ⟨2*(8*p.n)+i.val*8+j.val,by omega⟩

variable (r : Input p)
local notation "hold" => Word.Holds (pins r)
local notation "raw₀" => Arithmetic.response p r.reply
local notation "msg" => Prod.fst (Prod.snd (RowCheck.unpack p r.slot))
local notation "mat" => AlgebraicIetf.ofWords

theorem noise_holds (m : Fin N) :
    hold (noise m) (sample p (raw r m.val).toFin) := by
  have h : hold (fun k : Fin 16 => Expr.var (.noise m k)) (raw r m.val).toFin := by
    intro k
    rw [BitVec.ofFin_toFin]
    rfl
  exact h.lookup (sample p)

theorem message_holds (i j : Fin 8) :
    hold (message i j) (mat (Ietf.Encode p msg) i j) := by
  let v := Ietf.messageChunk p msg (Ietf.cellIndex i j)
  have h : hold (fun k : Fin p.b => Expr.var (.chunk i j k)) v.toFin := by
    intro k
    rw [BitVec.ofFin_toFin]
    rfl
  have step := h.lookup (fun z => (Ietf.ec p (BitVec.ofFin z)).toFin)
  rw [BitVec.ofFin_toFin] at step
  exact step

theorem sample_holds (i : Fin 8) (j : Fin p.n) (b : Bool) :
    hold (noise (index (p:=p) i j b))
      (mat (Ietf.SampleMatrix p raw₀ (if b then 8*p.n else 0) p.d 8 p.n) i j) := by
  have h := noise_holds r (index (p:=p) i j b)
  unfold sample at h
  rw [BitVec.ofFin_toFin] at h
  exact h

theorem tail_holds (i j : Fin 8) :
    hold (noise (tailIndex p i j))
      (mat (Ietf.SampleMatrix p raw₀ (2*(8*p.n)) p.d 8 8) i j) := by
  have h := noise_holds r (tailIndex p i j)
  unfold sample at h
  rw [BitVec.ofFin_toFin] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
