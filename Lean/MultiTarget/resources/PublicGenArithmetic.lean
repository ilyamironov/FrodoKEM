import PackedPrintPoly
import CoherentPayloadProfile
import UniformCCA

/-! Generate unary sizes from the four public unary clocks. A multiplication
is a nested loop in the existing register machine. The costs include the
state table even when the profile varies with the diagonal index. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

structure Input where
  p : Profile
  u : ℕ → ℕ
  c : ℕ → ℕ
  w : ℕ → ℕ
  q : ℕ → ℕ
  users : Unary u
  caps : Unary c
  work : Unary w
  depth : Unary q

def ofFamily {p : Profile} {U C W : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C) :
    Input := ⟨p,U,C,W,a.uniform.time,sz.users,sz.caps,a.widthGen,a.boundGen⟩

structure Stable (N : ℕ → ℕ) (x : ℕ → Input) : Prop where
  users : Good N (fun i => (x i).users)
  caps : Good N (fun i => (x i).caps)
  work : Good N (fun i => (x i).work)
  depth : Good N (fun i => (x i).depth)
  n : Poly fun i => (x i).p.n
  d : Poly fun i => (x i).p.d
  seed : Poly fun i => 8*(x i).p.seedSEBytes
  out : Poly fun i => 8*(x i).p.secBytes
  salt : Poly fun i => 8*(x i).p.saltBytes

inductive Param where
  | seed | out | field | salt | port | latch | reply | addr | hash | frame

def Param.value (p : Profile) : Param → ℕ
  | .seed => 8*p.seedSEBytes
  | .out => 8*p.secBytes
  | .field => p.secBytes*8
  | .salt => p.saltBytes*8
  | .port => portWidth p
  | .latch => Source.latchWidth p
  | .reply => Source.replyWidth p
  | .addr => addressWidth p
  | .hash => Figure5LimitedEncoding.bits p
  | .frame => Source.frameWidth p

variable {N : ℕ → ℕ} {x : ℕ → Input}

theorem Param.poly (h : Stable N x) (a : Param) :
    Poly fun i => a.value (x i).p := by
  obtain ⟨hp,hl,hr,ha⟩ := Source.Adaptive.Readout.Packed.Tick.profile_lengths
    (P:=fun i => (x i).p) h.n h.d h.seed h.out h.salt
  cases a with
  | seed => exact h.seed
  | out => exact h.out
  | field => simpa only [Param.value,Nat.mul_comm 8] using h.out
  | salt => simpa only [Param.value,Nat.mul_comm 8] using h.salt
  | port => exact hp
  | latch => exact hl
  | reply => exact hr
  | addr => exact ha
  | hash => exact hp.of_le (by intro i; unfold portWidth; simp only [Param.value]; omega)
  | frame =>
    simp only [Param.value,Source.Adaptive.Readout.Pulse.Payload.frame_bits]
    exact hp.add h.seed

inductive Expr where
  | u | c | w | q
  | param (a : Param)
  | lit (v : ℕ)
  | add (l r : Expr)
  | mul (l r : Expr)

namespace Expr
instance (n : ℕ) : OfNat Expr n := ⟨.lit n⟩
instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩

def eval (z : Input) : Expr → ℕ → ℕ
  | .u => z.u
  | .c => z.c
  | .w => z.w
  | .q => z.q
  | .param a => fun _ => a.value z.p
  | .lit n => fun _ => n
  | .add l r => fun n => l.eval z n + r.eval z n
  | .mul l r => fun n => l.eval z n * r.eval z n

def gen (z : Input) : (a : Expr) → Ticker 0 (a.eval z)
  | .u => .size z.users
  | .c => .size z.caps
  | .w => .size z.work
  | .q => .size z.depth
  | .param a => .const (a.value z.p)
  | .lit n => .const n
  | .add l r => (l.gen z).plus (r.gen z)
  | .mul l r => (Ticker.times (l.gen z).generate 1 (Ticker.size (r.gen z).generate)).cast
      (by intro n; change 1 * _ * _ = _ * _; rw [one_mul])

def price (z : Input) (a : Expr) (n : ℕ) := (a.gen z).cap n 0

theorem fits (z : Input) (a : Expr) (n : ℕ) :
    BitBudget.Fits (a.gen z).generate n (a.price z n) := (a.gen z).fits n

private theorem from_price (h : Stable N x) (a : Expr)
    (hp : Poly fun i => a.price (x i) (N i)) :
    Good N (fun i => (a.gen (x i)).generate) :=
  ⟨h.users.index,hp.of_le fun i => (a.fits (x i) (N i)).1,
    hp.of_le fun i => (a.fits (x i) (N i)).2⟩

theorem price_poly (h : Stable N x) (a : Expr) :
    Poly fun i => a.price (x i) (N i) := by
  induction a with
  | u => exact h.users.unary 0 (Poly.const 0)
  | c => exact h.caps.unary 0 (Poly.const 0)
  | w => exact h.work.unary 0 (Poly.const 0)
  | q => exact h.depth.unary 0 (Poly.const 0)
  | lit n => exact Diagonal.constant (N:=N) (R:=fun _ => 0) 0 (Poly.const n)
  | param a => exact Diagonal.constant (N:=N) (R:=fun _ => 0) 0 (a.poly h)
  | add _ _ L R => exact L.add R
  | mul l r L R =>
    have hl := from_price h l L
    have hr := from_price h r R
    have t := hr.unary 2 (hl.register 1 (Poly.const 0))
    exact (hl.table 1 t).add (hl.steps 1 (Poly.const 0) t)

theorem good (h : Stable N x) (a : Expr) :
    Good N (fun i => (a.gen (x i)).generate) :=
  from_price h a (a.price_poly h)

end Expr
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
