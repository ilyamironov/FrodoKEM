import SynthScan
import Polynomial

/-! Bit-length bounds for the scanner. The input wires are a one-hot user,
a ciphertext and salt, the packed slots, and banks of digests, keys and
cached public matrices. The caller pays for preparing these inputs.
A shared expansion lookup and a local reversible gate have separate
tariffs. Static wiring and the identity at the end of a list cost zero. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {m a u c : ℕ} {I : Type} [Fintype I]

open Arithmetic Simulation
open MatrixOracle.Cached (routedGates routedSpace copyWidth)

def copyBits (n d : ℕ) := 8*16 + n*8*d + n*n*d

def routeTime (n d field u : ℕ) :=
  (2*(18*field+10)+2*copyBits n d)*u + 8 + 1021*n^2*d^2

def routeSpace (n d field u : ℕ) :=
  3*u + 2*field + 2 + copyBits n d + 33*n*d

def tagBits (field salt : ℕ) := 1+(1+(field+salt))

def testTime (n d field salt u : ℕ) :=
  2*u*field + (2*routeTime n d field u + (8*tagBits field salt+1))

def localTime (n d seed field salt u m a : ℕ) :=
  2*(m*(2*seed+testTime n d field salt u)) + m*(a+7)

/-- t is the cost of one shared expansion lookup. g prices one local
gate from the reversible arithmetic, address transfer and prefix circuits. -/
def time (n d seed field salt u m a t g : ℕ) :=
  4*m*t + localTime n d seed field salt u m a * g

/-- One direction of a record save that keeps all hit flags live. The
two scans around the save cost twice this amount. The transposition
itself is a separate instruction. -/
def probeTime (n d seed field salt u m a t g : ℕ) :=
  2*m*t + (m*(2*seed+testTime n d field salt u) + m*(a+7))*g

/-- Hit and prefix bits, initial prefix, body match, tag comparison,
requested digest, expansion port and arithmetic work. -/
def aux (n d seed field salt u m : ℕ) :=
  2*m+2+3*tagBits field salt+field+(1+(seed+seed)+(512*n+1025))+
    routeSpace n d field u

def space (n d seed field salt u m a : ℕ) :=
  u*(copyBits n d+field+1) + (8*n*d+64*d) + salt + m*(a+seed+2) + (a+1) +
    aux n d seed field salt u m

theorem test_limit (p : Profile) (u : ℕ) :
    testBound p u ≤ testTime p.n p.d (8*p.secBytes) (8*p.saltBytes) u := by
  unfold testBound testTime
  rw [(MatrixOracle.Cached.linear p u).1]
  have h := (MatrixOracle.Cached.profile_limits p).2.2.1
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left h _)) _) _

def buffers (p : Profile) (u m : ℕ) :=
  2*m+2+3*RowCheck.tagWidth p+8*p.secBytes+(keyBits p+rowBits p)+routedSpace p u

theorem buffer_limit (p : Profile) (u m : ℕ) :
    buffers p u m ≤ aux p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u m := by
  have h := (MatrixOracle.Cached.profile_limits p).2.2.2
  have len : rowBits p = 512*p.n + 1025 := by
    unfold rowBits
    rw [(AdaptiveNoise.slot_counts p.n).1,(AdaptiveNoise.slot_counts p.n).2]
    omega
  unfold buffers aux
  rw [(MatrixOracle.Cached.linear p u).2,len]
  unfold routeSpace tagBits RowCheck.tagWidth copyWidth QSelected.keyWidth copyBits keyBits
  omega

theorem space_limit (p : Profile) (u m a : ℕ) :
    u*(copyWidth p+8*p.secBytes+1) + bodyBits p + 8*p.saltBytes +
    Fintype.card (TableBits m a (8*p.seedSEBytes)) + Fintype.card (Val a) + buffers p u m ≤
      space p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u m a := by
  have tab : Fintype.card (TableBits m a (8*p.seedSEBytes)) = m*(a+8*p.seedSEBytes+2) := by
    simp only [TableBits,Slot,Val,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    ring
  have out : Fintype.card (Val a) = a+1 := by simp [Val,Nat.add_comm]
  rw [tab,out]
  exact Nat.add_le_add_left (buffer_limit p u m) _

section Bill

variable [NeZero u]
  (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
  (dg : Fin u → Field p) (i : Fin u) (ct : Body p) (s : Salt p)
  (rows : Rows p m) (ans : Fin m → Bits (rowBits p))

/-- One traversal of the bank. The two address transfers each have one
controlled XOR per seed bit. The response is read and erased by the
two separately priced shared lookup gates. -/
def traverse (order : List (Fin m)) :=
  (order.map fun k =>
    2*(8*p.seedSEBytes) + (test keys A dg i ct s (rows k) (ans k) false).work).sum

theorem traverse_limit (order : List (Fin m)) :
    traverse keys A dg i ct s rows ans order ≤
    order.length*(2*(8*p.seedSEBytes)+testTime p.n p.d (8*p.secBytes) (8*p.saltBytes) u) := by
  induction order with
  | nil => simp [traverse]
  | cons k ks ih =>
    have h := (test_exact keys A dg i ct s (rows k) (ans k) false).2.2.2.2.trans
      (test_limit p u)
    rw [traverse,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ks.length,Nat.add_comm (ks.length*_)]
    exact Nat.add_le_add (Nat.add_le_add_left h _) ih

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a)

def elementary (b : Bits m) (dst : Val a → Bool) :=
  2*traverse keys A dg i ct s rows ans (List.finRange m) + (spread cx m rows b false dst).work

theorem elementary_limit (b : Bits m) (dst : Val a → Bool) :
    elementary keys A dg i ct s rows ans cx b dst ≤
      localTime p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u m a := by
  have h := traverse_limit keys A dg i ct s rows ans (List.finRange m)
  rw [List.length_finRange] at h
  rw [elementary,(spread_cost ..).2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _

end Bill

section Plan

variable [NeZero u] [LinearOrder (Derive p)] (cx : Address (Derive p) a)
  (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
  (dg : I → Fin u → Field p) (who : I → Fin u) (ct : I → Body p) (salt : I → Salt p)
  (rows : I → Rows p m)

theorem probe_time_limit (T : Table p) (x : I) (dst : Val a → Bool) (t g : ℕ) :
    let ans := fun k => publicCode p (.inr (T .enc (seeds rows x k)))
    let b := hit (seeds rows) (flags keys A dg who ct salt rows) T x
    (probe cx keys A dg who ct salt rows).queries*t +
      (traverse keys A (dg x) (who x) (ct x) (salt x) (rows x) ans (List.finRange m) +
        (spread cx m (rows x) b false dst).work)*g ≤
      probeTime p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u m a t g := by
  intro ans b
  have h := traverse_limit keys A (dg x) (who x) (ct x) (salt x) (rows x) ans (List.finRange m)
  rw [List.length_finRange] at h
  rw [Shared.Circuit.queries,probe_charge,mul_one,mul_zero,add_zero,(spread_cost ..).2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right g (Nat.add_le_add_right h _)) _

theorem time_limit (T : Table p) (x : I) (dst : Val a → Bool) (t g : ℕ) :
    let ans := fun k => publicCode p (.inr (T .enc (seeds rows x k)))
    let b := hit (seeds rows) (flags keys A dg who ct salt rows) T x
    (plan cx keys A dg who ct salt rows).queries*t +
        elementary keys A (dg x) (who x) (ct x) (salt x) (rows x) ans cx b dst*g ≤
      time p.n p.d (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) u m a t g := by
  intro ans b
  rw [plan_queries]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right g (elementary_limit ..)) _

end Plan

/-- Uniform even when every length, the two primitive prices, and the
capacity vary. None of the coefficients depends on an address or response
domain cardinality. -/
theorem polynomial {n d seed field salt users slots addr tariff gate : ℕ → ℕ}
    (hn : Poly n) (hd : Poly d) (hs : Poly seed) (hf : Poly field) (hr : Poly salt)
    (hu : Poly users) (hm : Poly slots) (ha : Poly addr) (ht : Poly tariff) (hg : Poly gate) :
    (Poly fun j => time (n j) (d j) (seed j) (field j) (salt j) (users j) (slots j) (addr j)
      (tariff j) (gate j)) ∧
    (Poly fun j => space (n j) (d j) (seed j) (field j) (salt j) (users j) (slots j) (addr j)) := by
  have key := ((Poly.const (8*16)).add ((hn.mul (Poly.const 8)).mul hd)).add ((hn.mul hn).mul hd)
  have tags := (Poly.const 1).add ((Poly.const 1).add (hf.add hr))
  have route := (((((Poly.const 2).mul (((Poly.const 18).mul hf).add (Poly.const 10))).add
    ((Poly.const 2).mul key)).mul hu).add (Poly.const 8)).add
      (((Poly.const 1021).mul (hn.pow 2)).mul (hd.pow 2))
  have test := (((Poly.const 2).mul hu).mul hf).add (((Poly.const 2).mul route).add
    (((Poly.const 8).mul tags).add (Poly.const 1)))
  have steps := ((Poly.const 2).mul (hm.mul (((Poly.const 2).mul hs).add test))).add
    (hm.mul (ha.add (Poly.const 7)))
  have bank := ((((Poly.const 3).mul hu).add ((Poly.const 2).mul hf)).add
    (Poly.const 2)).add key
  have arithmetic := bank.add (((Poly.const 33).mul hn).mul hd)
  have port := ((Poly.const 1).add (hs.add hs)).add
    (((Poly.const 512).mul hn).add (Poly.const 1025))
  have tmp := (((((((Poly.const 2).mul hm).add (Poly.const 2)).add
      ((Poly.const 3).mul tags)).add hf).add port).add arithmetic)
  have ct := (((Poly.const 8).mul hn).mul hd).add ((Poly.const 64).mul hd)
  have controls := ((hu.mul ((key.add hf).add (Poly.const 1))).add ct).add hr
  have rows := hm.mul ((ha.add hs).add (Poly.const 2))
  exact ⟨(((Poly.const 4).mul hm).mul ht).add (steps.mul hg),
    ((controls.add rows).add (ha.add (Poly.const 1))).add tmp⟩

theorem probe_polynomial {n d seed field salt users slots addr tariff gate : ℕ → ℕ}
    (hn : Poly n) (hd : Poly d) (hs : Poly seed) (hf : Poly field) (hr : Poly salt)
    (hu : Poly users) (hm : Poly slots) (ha : Poly addr) (ht : Poly tariff) (hg : Poly gate) :
    Poly fun j => probeTime (n j) (d j) (seed j) (field j) (salt j) (users j) (slots j) (addr j)
      (tariff j) (gate j) := by
  apply (polynomial hn hd hs hf hr hu hm ha ht hg).1.of_le
  intro j
  unfold probeTime time localTime
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (by omega) _))

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan
