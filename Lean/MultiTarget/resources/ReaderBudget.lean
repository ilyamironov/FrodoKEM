import PulseBounds
import PulseOrdinalGenArithmetic
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus

/-! A uniform polynomial in the four actual public dimensions. Taking a
maximum at each radius is used only to prove existence of two constants.
No search or table indexed by the radius occurs in the width printer. -/

abbrev Box4 (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)

def volume (f : ℕ → ℕ → ℕ → ℕ → ℕ) {n : ℕ} (x : Box4 n) :=
  f x.1.val x.2.1.val x.2.2.1.val x.2.2.2.val

def largest (f : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) :=
  Finset.univ.sup (volume f (n:=n))

theorem dominates (f : ℕ → ℕ → ℕ → ℕ → ℕ) {w u c q n : ℕ}
    (hw : w ≤ n) (hu : u ≤ n) (hc : c ≤ n) (hq : q ≤ n) :
    f w u c q ≤ largest f n :=
  Finset.le_sup (f:=volume f (n:=n))
    (Finset.mem_univ ((⟨w,by omega⟩,⟨u,by omega⟩,⟨c,by omega⟩,⟨q,by omega⟩) : Box4 n))

theorem polynomial_max (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ (W U C Q : ℕ → ℕ), Poly W → Poly U → Poly C → Poly Q →
      Poly (fun n => f (W n) (U n) (C n) (Q n))) :
    Poly (largest f) := by
  have existsAt (n : ℕ) : ∃ x : Box4 n, largest f n = volume f x := by
    obtain ⟨x,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (volume f (n:=n))
    exact ⟨x,eq⟩
  let x := fun n => (existsAt n).choose
  exact (h (fun n => (x n).1.val) (fun n => (x n).2.1.val)
    (fun n => (x n).2.2.1.val) (fun n => (x n).2.2.2.val)
    (Poly.size.of_le (fun n => Nat.le_of_lt_succ (x n).1.isLt))
    (Poly.size.of_le (fun n => Nat.le_of_lt_succ (x n).2.1.isLt))
    (Poly.size.of_le (fun n => Nat.le_of_lt_succ (x n).2.2.1.isLt))
    (Poly.size.of_le (fun n => Nat.le_of_lt_succ (x n).2.2.2.isLt))).of_le
      (fun n => (existsAt n).choose_spec.le)

def total (p : Profile) (bits w u c q : ℕ) :=
  innerWidth p w q (workspace p w u c q bits)

theorem total_poly (p : Profile) (bits : ℕ) : Poly (largest (total p bits)) := by
  apply polynomial_max
  intro W U C Q hw hu hc hq
  have hk := (bounds p hw hu hc hq bits 0).1
  have e := Physical.allocated_poly p hw (Poly.const (QuantumSparseStorage.SlotGates.addressWidth p))
    (((Poly.const 2).mul (hq.add hq)).add (Poly.const (Fintype.card (Derive p))))
    ((Poly.const 2).mul hq) hk
  exact e.of_le fun _ => Nat.le_succ _

def scale (p : Profile) (bits : ℕ) := (total_poly p bits).choose
def degree (p : Profile) (bits : ℕ) := (total_poly p bits).choose_spec.choose
def span (p : Profile) (bits w u c q : ℕ) :=
  scale p bits * (w+u+c+q+1) ^ degree p bits
def padding (p : Profile) (bits w u c q : ℕ) :=
  workspace p w u c q bits + (span p bits w u c q - total p bits w u c q)

theorem enough (p : Profile) (bits w u c q : ℕ) :
    total p bits w u c q ≤ span p bits w u c q :=
  (dominates (total p bits) (n:=w+u+c+q) (by omega) (by omega) (by omega) (by omega)).trans
    ((total_poly p bits).choose_spec.choose_spec _)

theorem exact_width (p : Profile) (bits w u c q : ℕ) :
    innerWidth p w q (padding p bits w u c q) = span p bits w u c q := by
  calc
    _ = total p bits w u c q + (span p bits w u c q - total p bits w u c q) := by
      simp only [padding,total,innerWidth,Physical.extra,add_assoc]
    _ = _ := Nat.add_sub_of_le (enough ..)

def power {D : ℕ → ℕ} (a : UnaryPlan D) : (k : ℕ) → UnaryPlan (fun n => (D n)^k)
  | 0 => by simp only [pow_zero]; exact UnaryPlan.const 1
  | k+1 => by simp only [pow_succ]; exact (power a k).mul a

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C) (bits : ℕ)

def spanPlan (sz : Sizes U C) (bits : ℕ) : UnaryPlan (fun n => span p bits (W n) (U n) (C n) (a.uniform.time n)) :=
  let w := UnaryPlan.ofUniform a.widthGen
  let u := UnaryPlan.ofUniform sz.users
  let c := UnaryPlan.ofUniform sz.caps
  let q := UnaryPlan.ofUniform a.boundGen
  (UnaryPlan.const (scale p bits)).mul
    (power ((((w.add u).add c).add q).add (UnaryPlan.const 1)) (degree p bits))

include sz in
theorem span_poly :
    Poly (fun n => span p bits (W n) (U n) (C n) (a.uniform.time n)) :=
  Streaming.unary_poly (spanPlan a sz bits).uniform

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
