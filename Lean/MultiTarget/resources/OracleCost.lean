import SharedStream
import SparseWidth
import SeededGame
import QuantumPreservation

/-! Time and space for the monitor in the finite-seed CPA inequality.
The same instructions are charged on the two branches. -/
namespace Frodo.Security.SeedOnly.Wire
open PrivateCoins Simulation
open GHS25.Selector.Shift (Law)
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Games Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c : ℕ} {I : Type} [Fintype I]

/-- A bijection from a bank of independent bits, in field coordinates. -/
def coefficients (p : Profile) (q : ℕ) :
    (Fin (seedBits q (Figure5LimitedEncoding.bits p)) → Bool) ≃ Coins p q :=
  ((finProdFinEquiv.symm.arrowCongr Figure5LimitedEncoding.bit).trans
    (Equiv.curry _ _ _)).trans
      (Equiv.piCongrRight fun _ => (Figure5LimitedEncoding.basis p).equivFun.symm.toEquiv)

theorem uniform_coefficients (p : Profile) (q : ℕ) :
    (flat _).map (coefficients p q) = flat (Coins p q) := flat_equiv _

structure BoundedMonitor (b : Simulation.Budget) (a : OracleMonitor p I) : Prop where
  calls : a.program.calls ≤ b.hashes
  shared : ∀ h, (a.atTape h).code.queries ≤ b.shared
  localOps : ∀ h, (a.atTape h).code.locals ≤ b.localOps
  size : Storage.bits I ≤ b.workspace

def monitorTime (b : Simulation.Budget) (a : OracleMonitor p I) (L j : ℕ)
    (seed : Coins p (b.length L)) :=
  b.setup L + ((a.atTape (eval seed)).execute j).charge b.access (b.localPrice L)

def monitorSpace (b : Simulation.Budget) (_a : OracleMonitor p I) (L : ℕ) :=
  b.frontSpace + b.live*b.unit + seedBits (b.length L) (Figure5LimitedEncoding.bits p) +
    Shared.space (Storage.bits I) (b.scratch L)

theorem monitor_cost (b : Simulation.Budget) (a : OracleMonitor p I)
    (h : BoundedMonitor b a) (field : b.field = Figure5LimitedEncoding.bits p)
    (mode : Public.Mode) (j : Fin (Meter.draws mode)) (seed : Coins p (b.length (Meter.draws mode))) :
    monitorTime b a (Meter.draws mode) j seed ≤ b.time (Meter.draws mode) ∧
    monitorSpace b a (Meter.draws mode) ≤ b.space (Meter.draws mode) := by
  have x := (a.atTape (eval seed)).resources (h.shared _) (h.localOps _) h.size mode j
    b.access (b.localPrice (Meter.draws mode)) (b.scratch (Meter.draws mode))
  refine ⟨Nat.add_le_add_left x.2.1 _, ?_⟩
  unfold monitorSpace Simulation.Budget.space Shared.space
  rw [←field]
  exact Nat.add_le_add_left (Nat.add_le_add_right h.size _) _

/-- Every sequence of public data, seeds and iteration choices has
the same polynomial majorants. Even the workspace type may vary. -/
theorem monitor_preservation {profiles : ℕ → Profile} {register : ℕ → Type}
    [∀ k, Fintype (register k)] {budgets : ℕ → Simulation.Budget}
    (reg : Regular budgets) (a : ∀ k, OracleMonitor (profiles k) (register k))
    (bounds : ∀ k, BoundedMonitor (budgets k) (a k))
    (field : ∀ k, (budgets k).field = Figure5LimitedEncoding.bits (profiles k))
    (mode : ℕ → Public.Mode) (window : Poly fun k => Meter.draws (mode k))
    (j : ∀ k, Fin (Meter.draws (mode k)))
    (seed : ∀ k, Coins (profiles k) ((budgets k).length (Meter.draws (mode k)))) :
    Poly (fun k => monitorTime (budgets k) (a k) (Meter.draws (mode k)) (j k) (seed k)) ∧
    Poly (fun k => monitorSpace (budgets k) (a k) (Meter.draws (mode k))) := by
  obtain ⟨time,space⟩ := quantum_preservation reg window
  have h := fun k => monitor_cost (budgets k) (a k) (bounds k) (field k) (mode k) (j k) (seed k)
  exact ⟨time.of_le fun k => (h k).1, space.of_le fun k => (h k).2⟩

variable {X W : Type} [Fintype X] [Fintype W] {n : ℕ} [LinearOrder (Derive p)]
    [NeZero u] [NeZero c] [Fintype (Setup p u)]
    (μ : Law X) (base : X → Ietf.Primitives) (B : X → PublicData p u c → OracleMonitor p I)
    (b : Simulation.Budget) (A : X → Table p → Parallel.Strategy p W n u) (D Q d : ℕ)
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)

/-- The builder is checked at one pass for every public input. All coin,
inverse and amplification costs then use its own code and fixed layout. -/
theorem publicCCA_cost
    (ok : ∀ x, Shared.Implements (fullMachine (B x)) (base x) (A x) D Q d (fit x))
    (bound : ∀ x z, BoundedMonitor b (B x z))
    (layout : b.users = u ∧ b.cap = c ∧ b.probes = Q+d ∧ b.field = Figure5LimitedEncoding.bits p)
    (large : 4 ≤ Fintype.card (Seed p)) (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (hδ : publicJointFail μ base A c D Q d fit ≤ δ) :
    publicJointAdv μ base A c ≤ publicLoss μ p base u c Q d L hL δ
      (shortJoint μ base B b.hashes) ∧
    ∀ x z (mode : Public.Mode) (j : Fin (Meter.draws mode))
      (seed : Coins p (b.length (Meter.draws mode))),
      monitorTime b (B x z) (Meter.draws mode) j seed ≤ b.time (Meter.draws mode) ∧
      monitorSpace b (B x z) (Meter.draws mode) ≤ b.space (Meter.draws mode) :=
  ⟨publicCCA_short μ base B b.hashes A D Q d fit (fun x z => (bound x z).calls) ok
    large L hL size δ hδ,
   fun x z => monitor_cost b (B x z) (bound x z) layout.2.2.2⟩

end
end Frodo.Security.SeedOnly.Wire

namespace Frodo.Security.Simulation
open QuantumPuncture.Rewind SeedOnly.SparseDB
open scoped Classical
noncomputable section

/-- Width for the packed controller, retaining the whole history. -/
theorem packed_width (F M Z Y : Type) [Fintype F] [Fintype M] [Fintype Z] [Fintype Y]
    (h q a b : ℕ) :
    Storage.bits (Packed F M Z Y h q a b) ≤
      Storage.bits F + (Storage.bits M + (Storage.bits Z + (q+2)*(a+b+2)) + Storage.bits Y*h) := by
  have card (A : Type) [Fintype A] : Fintype.card A ≤ 2 ^ Storage.bits A :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [packed_card, pow_add, pow_add, pow_add, pow_add, pow_mul 2 (Storage.bits Y) h]
  exact Nat.mul_le_mul (card F) (Nat.mul_le_mul (Nat.mul_le_mul (card M)
    (Nat.mul_le_mul_right _ (card Z))) (Nat.pow_le_pow_left (card Y) h))

theorem packed_preservation {F M Z Y : ℕ → Type}
    [∀ n, Fintype (F n)] [∀ n, Fintype (M n)] [∀ n, Fintype (Z n)] [∀ n, Fintype (Y n)]
    {h q a b : ℕ → ℕ} (hf : Poly fun n => Storage.bits (F n))
    (hm : Poly fun n => Storage.bits (M n)) (hz : Poly fun n => Storage.bits (Z n))
    (hy : Poly fun n => Storage.bits (Y n)) (hh : Poly h) (hq : Poly q) (ha : Poly a) (hb : Poly b) :
    Poly (fun n => Storage.bits (Packed (F n) (M n) (Z n) (Y n) (h n) (q n) (a n) (b n))) := by
  have cells := (hq.add (Poly.const 2)).mul ((ha.add hb).add (Poly.const 2))
  exact (hf.add ((hm.add (hz.add cells)).add (hy.mul hh))).of_le fun n => packed_width ..

/-- Count the actual visits in a compiled plan. A rate is per controlled
instruction, including its inverse and all addressing and control work. -/
theorem trace_preservation {I J M H : ℕ → Type} [∀ n, Fintype (I n)]
    {msg : ∀ n, H n → J n → M n} {t k front : ℕ → ℕ}
    (plans : ∀ n, Control.Compiled (I n) (J n) (M n) (H n) (msg n) (t n) (k n))
    (r : ℕ → Meter.Rates) (mode : ℕ → Public.Mode) (j : ∀ n, Fin (Meter.draws (mode n)))
    (f : Poly front) (ht : Poly t) (hk : Poly k) (hl : Poly fun n => Meter.draws (mode n))
    (init : Poly fun n => (r n).prepare) (prep : Poly fun n => (r n).probePrepare)
    (ref : Poly fun n => (r n).reference) (gen : Poly fun n => (r n).generate)
    (cmp : Poly fun n => (r n).compare) (flag : Poly fun n => (r n).flag)
    (dec : Poly fun n => (r n).decision) (hit : Poly fun n => (r n).hit)
    (start : Poly fun n => (r n).initial) :
    Poly (fun n => Meter.pathTime (front n) (r n) (plans n).plan (j n).val) := by
  have two := Poly.const 2
  have visit := ((prep.add ref).add (two.mul (gen.add (hk.mul cmp)))).add flag
  have pass := (init.add (two.mul (ht.mul visit))).add dec
  have passes := ((two.mul hl).sub (g:=fun _ => 1)).mul pass
  have phase := (hl.sub (g:=fun _ => 1)).mul (hit.add start)
  exact ((f.add passes).add phase).of_le fun n =>
    Meter.time_le _ _ (plans n) (mode n) (j n)

end
end Frodo.Security.Simulation

namespace Frodo.Security.Simulation
open Frodo Figure5Profile Figure5Expansion Figure5Matching Figure5Matching.Resources
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 6000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

/-- Use one source certificate for the three charges. No address cover
is passed to the evaluator. -/
theorem lazy_access {p : Profile} {u : ℕ} {W : Type} (params : W → Ietf.Primitives)
    (A : W × Setup p → Attacker p u) (x : W) (g : SeedMap) (pub : Fin u → Pub p)
    (cap b a : ℕ) (src : Shared.Reads b a (fun T => A (x,g,T) pub))
    (prices : Prices) (rate width seed : ℕ) :
    Shared.Access (b+a^2) (fun T => Lazy.experiment p u cap params A (x,g,T) pub) ∧
    ∀ T, Lazy.Local prices cap seed a (A (x,g,T) pub) 0 0 (Lazy.work (Lazy.localPrice prices cap) a) ∧
      Lazy.Checked rate (Lazy.experiment p u cap params A (x,g,T) pub) []
        (Lazy.work rate (5*a+1)) (5*a+1) ∧
      width*(5*a+1)+width ≤ Lazy.space width (5*a+1) := by
  refine ⟨Shared.experiment pub params A x g b a src,fun T => ?_⟩
  have bound := src.ordinary T
  exact ⟨Lazy.local_checked prices cap seed a _ bound,
    Lazy.run_checked rate width _ (5*a+1)
      (Lazy.program_bound _ (wire p) _ u cap (A (x,g,T)) (parseRow p) pub a bound)⟩

/-- Use this version when a shared query is priced separately. Its live
query registers must be counted in the source and primitive scratch. -/
theorem classical_oracle_preservation {p : ℕ → Prices} {u c a b k rate width seed : ℕ → ℕ}
    (hp : ClassicalPrices p c seed) (hu : Poly u) (hc : Poly c)
    (ha : Poly a) (hb : Poly b) (hk : Poly k) (hr : Poly rate) (hw : Poly width) :
    Poly (fun n => classicalTime (p n) (u n) (c n) (a n) (rate n) + (b n + (a n)^2) * k n) ∧
    Poly (fun n => classicalSpace (p n) (u n) (c n) (a n) (seed n) (width n)) := by
  obtain ⟨work,space⟩ := classical_preservation hp hu hc ha hr hw
  exact ⟨work.add ((hb.add (ha.pow 2)).mul hk),space⟩

end
end Frodo.Security.Simulation
