import Polynomial
import LazyLocal
import SparseCost
import FiniteCoins

/-! Polynomial closure of the individual simulator operations. Input sizes
are counts and bit widths. No factor is the number of possible addresses. -/
namespace Frodo.Security.Simulation
open Figure5Matching.Resources SeedOnly QuantumSparseStorage.SlotGates
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

variable {q d a b x y z l t s : ℕ → ℕ}

/-- Each row of a linear search costs a comparison, including the miss case. -/
theorem lazy_bound (hq : Poly q) (ht : Poly t) (hs : Poly s) :
    Poly (fun n => Lazy.work (t n) (5*q n+1)) ∧
    Poly (fun n => Lazy.space (s n) (5*q n+1)) := by
  have h := (((Poly.const 5).mul hq).add (Poly.const 1)).add (Poly.const 1)
  exact ⟨ht.mul (h.pow 2),hs.mul h⟩

theorem shared_bound (hl : Poly l) (hq : Poly q) (hd : Poly d) (hx : Poly x)
    (hy : Poly y) (ht : Poly t) (hs : Poly s) :
    Poly (fun n => Shared.work (l n) (q n) (d n) (x n) (y n)) ∧
    Poly (fun n => Shared.space (t n) (s n)) := by
  have double := Poly.const 2
  exact ⟨(((double.mul hl).sub (g:=fun _ => 1)).mul ((hq.mul hx).add (hd.mul hy))).add
    ((double.mul (hl.sub (g:=fun _ => 1))).mul hy), ht.add hs⟩

theorem finite_coins (hq : Poly q) (hb : Poly b) :
    Poly (fun n => PrivateCoins.queryWork (q n) (b n)) ∧
    Poly (fun n => PrivateCoins.seedBits (q n) (b n)) := by
  have layer := (((Poly.const 6).mul (hb.pow 3)).add ((Poly.const 2).mul (hb.pow 2))).add
    ((Poly.const 3).mul hb)
  have coeff := (Poly.const 2).mul hq
  exact ⟨((Poly.const 2).mul (coeff.mul layer)).add hb,coeff.mul hb⟩

theorem routing (hq : Poly q) (ha : Poly a) (hb : Poly b) :
    Poly (fun n => routeBudget (q n) (a n) (b n)) := by
  have two := Poly.const 2
  have r := hb.add (Poly.const 1)
  have bank := hq.mul ((ha.add hb).add two)
  have left := r.mul (hq.mul ((two.mul ha).add (Poly.const 4)))
  have right := two.mul (bank.mul (hq.mul ((two.mul ha).add (Poly.const 10))))
  exact ((two.mul (left.add right)).add (two.mul bank)).add r

theorem sparse_bound (hq : Poly q) (ha : Poly a) (hb : Poly b) (hx : Poly x)
    (hy : Poly y) (hz : Poly z) (hs : Poly s) :
    Poly (fun n => SparseDB.readWork (q n) (a n) (b n) (x n) (y n)) ∧
    Poly (fun n => SparseDB.extractWork (q n) (a n) (z n)) ∧
    Poly (fun n => SparseDB.space (q n) (a n) (b n) (s n)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have slots := hq.add two
  have route := routing slots ha hb
  have cell := ((Poly.const 8).mul hb).add one
  have bank := slots.mul ((ha.add hb).add two)
  have wires := (((two.mul bank).add (hb.add one)).add hb).add ha
  exact ⟨(((two.mul hx).add (two.mul route)).add (two.mul cell)).add hy,
    slots.mul (((two.mul hz).add ha).add (Poly.const 3)),
    (((wires.add route).add (two.mul slots)).add (ha.add one)).add hs⟩

/-- Source cost includes its own shared calls. Setup excludes full-table
generation. A separate cache holds only the private oracle rows touched. -/
def classicalTime (p : Prices) (u c steps price : ℕ) :=
  p.sourceTime + p.setupTime + u*p.fallbackTime +
    Lazy.work (Lazy.localPrice p c) steps + Lazy.work price (5*steps+1)

def classicalSpace (p : Prices) (u c steps seedWidth width : ℕ) :=
  p.sourceSpace + p.setupSpace + p.scratch + u*p.fallbackSpace + u*c*p.cipherSpace +
    Lazy.space (Lazy.localWidth p seedWidth) steps + Lazy.space width (5*steps+1)

structure ClassicalPrices (p : ℕ → Prices) (c seedWidth : ℕ → ℕ) : Prop where
  source : Poly fun n => (p n).sourceTime
  setup : Poly fun n => (p n).setupTime
  fallback : Poly fun n => (p n).fallbackTime
  sourceBits : Poly fun n => (p n).sourceSpace
  setupBits : Poly fun n => (p n).setupSpace
  scratch : Poly fun n => (p n).scratch
  fallbackBits : Poly fun n => (p n).fallbackSpace
  cipherBits : Poly fun n => (p n).cipherSpace
  step : Poly fun n => Lazy.localPrice (p n) (c n)
  record : Poly fun n => Lazy.localWidth (p n) (seedWidth n)

theorem classical_preservation {p : ℕ → Prices} {u c : ℕ → ℕ}
    (hp : ClassicalPrices p c b) (hu : Poly u) (hc : Poly c)
    (hq : Poly q) (ht : Poly t) (hs : Poly s) :
    Poly (fun n => classicalTime (p n) (u n) (c n) (q n) (t n)) ∧
    Poly (fun n => classicalSpace (p n) (u n) (c n) (q n) (b n) (s n)) := by
  obtain ⟨time,space⟩ := lazy_bound hq ht hs
  have len := hq.add (Poly.const 1)
  have setup := (hp.source.add hp.setup).add (hu.mul hp.fallback)
  have buffers := ((hp.sourceBits.add hp.setupBits).add hp.scratch).add (hu.mul hp.fallbackBits)
  exact ⟨(setup.add (hp.step.mul (len.pow 2))).add time,
    ((buffers.add ((hu.mul hc).mul hp.cipherBits)).add (hp.record.mul len)).add space⟩

end Frodo.Security.Simulation
