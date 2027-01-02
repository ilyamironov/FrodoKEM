import BitBudget
import MatScheduleGame

/-! Bit-length contract for the existing adaptive execution. The six
implementation inequalities are additional obligations on a compiler.
They do not follow from fixed-profile polynomiality. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.BitContract
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit BitBudget
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {users caps work wires : ℕ → ℕ}

/-- This is the complete size parameter. The cache and the amplification
window are bounded by their public maxima, including in the short run. -/
def scale (p : Profile) (n u c w t : ℕ) :=
  n + w + inputSize p u c + u*(p.n*(p.n*p.d)) + u*c + drawBits p u c +
    u*p.n + rowPrice p + addressBits p + bits p + portWidth p + t + 2*(2*t+1)

theorem row_length (p : Profile) : rowBits p = 512*p.n + 1025 := by
  unfold rowBits
  rw [(AdaptiveNoise.slot_counts p.n).1,(AdaptiveNoise.slot_counts p.n).2]
  omega

theorem lengths_only (p : Profile) (n u c w t : ℕ) :
    let key := 8*p.pkBytes
    let body := 8*(p.packedBytes 8 p.n + p.packedBytes 8 8)
    let salt := 8*p.saltBytes
    let field := 8*p.secBytes
    let m := max key (body+salt+field) + 1 + field
    let port := (1+(8*p.seedSEBytes+8*p.seedSEBytes) + (512*p.n+1025)) + (m+field)
    scale p n u c w t =
      n + w + (u*key+(u*field+u*(c*(salt+(field+(field+(body+field))))))) +
        u*(p.n*(p.n*p.d)) + u*c + ((u+4*(u*c))*field+u*c*salt) + u*p.n +
        (2*(128+p.n)+1) + (128+p.n) + m + port + t + 2*(2*t+1) := by
  dsimp only
  unfold scale inputSize challengeSize portWidth keyBits rowPrice addressBits
  rw [drawBits_eq, row_length]
  simp only [bits,Figure5LimitedEncoding.extra,Nat.mul_comm p.secBytes,
    Nat.mul_comm p.saltBytes]

/-- All profile lengths may vary at the same time. In particular, the
polynomial for this scale never uses a cardinality as its coefficient. -/
theorem scale_poly (P : ℕ → Profile) {N U C W T : ℕ → ℕ}
    (n : Poly N) (u : Poly U) (c : Poly C) (w : Poly W) (t : Poly T)
    (dim : Poly fun i => (P i).n) (digits : Poly fun i => (P i).d)
    (seed : Poly fun i => (P i).seedSEBytes) (sec : Poly fun i => (P i).secBytes)
    (salts : Poly fun i => (P i).saltBytes) (pk : Poly fun i => (P i).pkBytes)
    (ct : Poly fun i => (P i).packedBytes 8 (P i).n + (P i).packedBytes 8 8) :
    Poly (fun i => scale (P i) (N i) (U i) (C i) (W i) (T i)) := by
  simp_rw [lengths_only]
  have key := (Poly.const 8).mul pk
  have body := (Poly.const 8).mul ct
  have salt := (Poly.const 8).mul salts
  have field := (Poly.const 8).mul sec
  have s := (Poly.const 8).mul seed
  have hi := (body.add salt).add field
  have mx : Poly (fun i => max (8*(P i).pkBytes)
      (8*((P i).packedBytes 8 (P i).n+(P i).packedBytes 8 8)+
        8*(P i).saltBytes+8*(P i).secBytes)) :=
    (key.add hi).of_le (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have m := (mx.add (Poly.const 1)).add field
  have port := (((Poly.const 1).add (s.add s)).add
    (((Poly.const 512).mul dim).add (Poly.const 1025))).add (m.add field)
  have packet := (u.mul key).add ((u.mul field).add (u.mul (c.mul
    (salt.add (field.add (field.add (body.add field)))))))
  have front := ((((n.add w).add packet).add (u.mul (dim.mul (dim.mul digits)))).add
    (u.mul c)).add (((u.add ((Poly.const 4).mul (u.mul c))).mul field).add ((u.mul c).mul salt))
  have mat := (Poly.const 128).add dim
  have two := Poly.const 2
  have pre := ((front.add (u.mul dim)).add ((two.mul mat).add (Poly.const 1))).add mat
  exact (((pre.add m).add port).add t).add (two.mul ((two.mul t).add (Poly.const 1)))

variable (s : Sizes users caps) (a : Source.Family p users work)
  (b : Schedule p users caps wires)

def size {caps : ℕ → ℕ} (n : ℕ) := scale p n (users n) (caps n) (work n) (probes a n)

def actual (n l : ℕ) : Bill where
  setupTime := setupTime s a n
  setupSpace := setupSpace s a n
  emitTime := b.uniform.time n + b.widthGen.time n + b.boundGen.time n
  emitSpace := b.uniform.space n (b.inputLen n) + b.widthGen.space n 0 + b.boundGen.space n 0
  clock := b.uniform.time n
  wires := wires n
  inputBits := b.inputLen n
  slots := users n*caps n
  drawBits := drawBits p (users n) (caps n)
  rows := b.rowCalls n
  rowCost := rowPrice p
  address := b.portBits
  field := bits p
  port := portWidth p
  probes := probes a n
  log := l
  window := 2^l

theorem exact_cost (n l : ℕ) :
    (actual s a b n l).time = setupTime s a n + b.time n (probes a n) l ∧
    (actual s a b n l).space = setupSpace s a n + b.space n (probes a n) l :=
  ⟨rfl,rfl⟩

def Allowed (t l : ℕ) := l = 0 ∨ l = logWindow t

theorem window (t l : ℕ) (h : Allowed t l) : 2^l ≤ 2*(2*t+1) := by
  rcases h with rfl | rfl
  · simp; omega
  let v := Nat.sqrt (2*t-1)+1
  have hv : v ≤ 2*t+1 := by have := Nat.sqrt_le_self (2*t-1); omega
  change 2 ^ Nat.clog 2 v ≤ _
  cases e : Nat.clog 2 v with
  | zero => simp; omega
  | succ j =>
    have hj : 2^j < v := lt_of_not_ge fun he =>
      Nat.not_succ_le_self j (e.symm.le.trans (Nat.clog_le_of_le_pow he))
    rw [pow_succ,mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (hj.le.trans hv)

theorem lengths (n l : ℕ) (h : Allowed (probes a n) l) :
    (actual s a b n l).Lengths (size (caps:=caps) a n) := by
  have hw := window _ _ h
  have hl : l ≤ 2^l := Nat.lt_two_pow_self.le
  unfold size scale
  constructor <;> dsimp only [actual, Schedule.inputLen, Schedule.rowCalls, Schedule.portBits]
    <;> first | omega | split <;> omega

/-- The generator and width checks do not depend on the iteration count. -/
def Paid (cs : List ℕ) (n : ℕ) :=
  (actual s a b n 0).Implementation (BitBudget.eval cs (size (caps:=caps) a n))

theorem paid_mode (cs : List ℕ) (n l : ℕ) (h : Paid s a b cs n) :
    (actual s a b n l).Implementation (BitBudget.eval cs (size (caps:=caps) a n)) :=
  ⟨h.setup,h.auxiliary,h.emit,h.memory,h.clock,h.width⟩

def ceiling {caps : ℕ → ℕ} (cs : List ℕ) (n : ℕ) :=
  Bill.upper (size (caps:=caps) a n) (BitBudget.eval cs (size (caps:=caps) a n))

theorem prices (cs : List ℕ) (n l : ℕ) (paid : Paid s a b cs n)
    (h : Allowed (probes a n) l) :
    setupTime s a n + b.time n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).time ∧
    setupSpace s a n + b.space n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).space :=
  Bill.bound _ (paid_mode s a b cs n l paid) (lengths s a b n l h)

theorem execution (cs : List ℕ) (n l : ℕ) (paid : Paid s a b cs n)
    (h : Allowed (probes a n) l) (A : Oracle p) (z : PublicData p (users n) (caps n))
    (j : Fin (2^l)) (seed : Coins p (b.bound n l)) :
    setupTime s a n + b.runTime (probes a n) n l j A z ≤ (ceiling (caps:=caps) a cs n).time ∧
    setupSpace s a n + b.allocated n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).space := by
  rw [Schedule.runTime_eq]
  obtain ⟨t,m⟩ := b.limits n (probes a n) l A z j seed
  obtain ⟨pt,pm⟩ := prices s a b cs n l paid h
  exact ⟨(Nat.add_le_add_left t _).trans pt,(Nat.add_le_add_left m _).trans pm⟩

/-- A diagonal family can change profile, schedule and source size.
The same list of coefficients must work at every index. -/
structure Instance where
  profile : Profile
  u : ℕ → ℕ
  c : ℕ → ℕ
  w : ℕ → ℕ
  v : ℕ → ℕ
  sizes : Sizes u c
  source : Source.Family profile u w
  target : Schedule profile u c v
  n : ℕ
  log : ℕ
  valid : Allowed (probes source n) log

namespace Instance
def length (x : Instance) := size (caps:=x.c) x.source x.n
def bill (x : Instance) := actual x.sizes x.source x.target x.n x.log

theorem varying (cs : List ℕ) (jobs : ℕ → Instance)
    (small : Poly (fun i => (jobs i).length))
    (paid : ∀ i, let x := jobs i
                 Paid x.sizes x.source x.target cs x.n) :
    Poly (fun i => (jobs i).bill.time) ∧ Poly (fun i => (jobs i).bill.space) := by
  apply Bill.varying cs small (fun i => (jobs i).bill)
  · exact fun i => lengths _ _ _ _ _ (jobs i).valid
  · exact fun i => paid_mode _ _ _ cs _ _ (paid i)

end Instance

variable {X : Type} (base : X → Ietf.Primitives) [LinearOrder (Derive p)]
  [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]

/-- Preserve the full correspondence requirement on the *same* schedule
whose description, primitive evaluation, and work space are charged. -/
structure Certified (cs : List ℕ) : Prop where
  semantics : ∀ n, Corresponds a b base n
  resources : ∀ n, Paid s a b cs n

theorem certified (cs : List ℕ) (ok : Certified s a b base cs) (n : ℕ) :
    Corresponds a b base n ∧ ∀ l, Allowed (probes a n) l →
      ∀ A z (j : Fin (2^l)) (_ : Coins p (b.bound n l)),
        setupTime s a n + b.runTime (probes a n) n l j A z ≤ (ceiling (caps:=caps) a cs n).time ∧
        setupSpace s a n + b.allocated n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).space :=
  ⟨ok.semantics n,fun l => execution s a b cs n l (ok.resources n)⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.BitContract
