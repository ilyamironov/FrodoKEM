import PhysLayoutInit
import QAdaptive

/-! # A fixed allocation for every source clock

An observation adds one record, a decapsulation at most two. Each is
a distinct source event. The same two-record budget per clock tick
therefore covers all histories and all completions of the oracles.
The scratch parameter prices work wires outside the live representation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open Source.Translate SparseDB
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a H h q k : ℕ}
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation Games SHAKEMatrix
open private Frodo.Security.SeedOnly.Wire.lanes_height from Height
variable [LinearOrder (Derive p)]
variable {u c : ℕ}

theorem scheduled_height {T : Table p} {s : Source.Act p w u} (bound : Source.Scheduled T k s)
    (g : G₁ p) (past : History p u c) :
    Transport.height (Wire.emit g (Parallel.compile s) past) ≤ 2*k := by
  induction bound generalizing past with
  | stop => exact Nat.zero_le _
  | @delay k s _ ih =>
    exact (ih past).trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
  | @gate k s _ _ ih | @expand k s _ ih =>
    exact (ih past).trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
  | @transform k s _ ih =>
    rw [Parallel.compile,Wire.emit,Transport.height,Frodo.Security.SeedOnly.Wire.lanes_height]
    exact (ih past).trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
  | @observe k i _ _ ih =>
    rw [Parallel.compile,Wire.emit,Transport.height]
    exact (Nat.add_le_add_right (Finset.sup_le fun o _ => ih o past) 1).trans (by omega)
  | @challenge k j _ _ ih =>
    rw [Parallel.compile,Wire.emit]
    split
    · rw [Transport.height]
      exact (Finset.sup_le fun o _ => ih _ _).trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
    · exact Nat.zero_le _
  | @decap k j ct _ _ ih =>
    rw [Parallel.compile,Wire.emit,Transport.height]
    exact (Nat.add_le_add_right (Finset.sup_le fun o _ => ih o past) 2).trans (by omega)

variable {users work : ℕ → ℕ} (f : Source.Family p users work)
  (n : ℕ) [NeZero (users n)] (c : ℕ) (pubs : Fin (users n) → Pub p)
  (T : Table p) (g : G₁ p)

theorem height_le :
    Transport.height (Source.Adaptive.program f n c pubs T g) ≤ 2*f.uniform.time n := by
  rw [Source.Adaptive.generated]
  exact (scheduled_height (f.scheduled n T pubs) g _).trans
    (Nat.mul_le_mul_left _ (f.uniform.length n pubs))

def allocated (p : Profile) (w a q H k : ℕ) :=
  Source.Translate.width p w + (extra p w a q H k + 1)

def familyLayout (cx : Address (Derive p) a) (k : ℕ) (m₀ : Field p)
    (y₀ : Entry p (work n)) :
    Assembly.Layout (cost p (work n) (Transport.height (Source.Adaptive.program f n c pubs T g)))
      (2*(f.uniform.time n + f.uniform.time n))
      (Register p (allocated p (work n) a (2*(f.uniform.time n + f.uniform.time n))
        (2*f.uniform.time n) k)) :=
  layout cx _ _ k m₀ y₀ (height_le f n c pubs T g)

/-- The source history height affects the embedding proof. The widths
do not depend on the public keys or the oracle values. -/
theorem allocated_poly (p : Profile) {work addr slots height scratch : ℕ → ℕ}
    (hw : Poly work) (ha : Poly addr) (hq : Poly slots) (hh : Poly height) (hk : Poly scratch) :
    Poly (fun i => allocated p (work i) (addr i) (slots i) (height i) (scratch i)) := by
  have one := Poly.const 1
  have port := (Poly.const (spill p)).add (hw.add one)
  have tag := one.add ((one.add (((Poly.const (Source.frameWidth p)).add
    (hw.add one)).add (Poly.const (1+addressWidth p)))).add (Poly.const (8*p.secBytes)))
  have tab := (hq.add (Poly.const 2)).mul (one.add (ha.add (Poly.const (1+8*p.seedSEBytes))))
  exact port.add ((one.add ((Poly.const (8*p.secBytes)).add (tab.add ((hh.mul tag).add hk)))).add one)

theorem family_poly (a : ℕ) {scratch : ℕ → ℕ} (hk : Poly scratch) :
    Poly (fun i => allocated p (work i) a (2*(f.uniform.time i + f.uniform.time i))
      (2*f.uniform.time i) (scratch i)) := by
  have t := f.uniform.polynomial
  exact allocated_poly p f.width_poly (Poly.const a)
    ((Poly.const 2).mul (t.add t)) ((Poly.const 2).mul t) hk

end
end Frodo.Security.SeedOnly.UniformGate.Physical
