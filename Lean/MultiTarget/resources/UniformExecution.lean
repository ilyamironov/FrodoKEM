import UniformGame
import UniformWindow

/-! A single family statement. The source and its reversible presentation
are fixed before quantifying over input lengths and public data. The clock
for the source, both public dimensions and the iteration counter are charged
to the simulation. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open GHS25.Selector.Shift (Law)
open UniformCircuit
variable {users caps work wires : ℕ → ℕ}
variable (s : Sizes users caps) (a : Source.Family p users work) (b : Schedule p users caps wires)
variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)
  [LinearOrder (Derive p)]

/-- Both readouts may allocate the same public counters. -/
def setupTime (n : ℕ) :=
  s.users.time n + s.caps.time n + a.boundGen.time n + windowTicks (probes a n)

def setupSpace (n : ℕ) :=
  s.users.space n 0 + s.caps.space n 0 + a.boundGen.space n 0 + windowSpace (probes a n)

def time (l : ℕ → ℕ) (n : ℕ) :=
  setupTime s a n + b.time n (probes a n) (l n)

def space (l : ℕ → ℕ) (n : ℕ) :=
  setupSpace s a n + b.space n (probes a n) (l n)

theorem bounds (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    Poly (time s a b l) ∧ Poly (space s a b l) := by
  obtain ⟨u,c⟩ := s.polynomial
  obtain ⟨ht,hs⟩ := b.preservation u c (probes_poly a) h
  have z := Poly.const 0
  have gen := (s.users.polynomial.add s.caps.polynomial).add a.boundGen.polynomial
  have mem := ((s.users.space_poly z).add (s.caps.space_poly z)).add (a.boundGen.space_poly z)
  exact ⟨(gen.add (windowTicks_poly (probes_poly a))).add ht,
    (mem.add (windowSpace_poly (probes_poly a))).add hs⟩

def amplify (n : ℕ) := logWindow (probes a n)

/-- Includes the machines which emit public dimensions and the source
clock. The generator of the monitor description and its own limits are
already included in runTime and allocated. -/
theorem executed (l : ℕ → ℕ) (n : ℕ) (z : PublicData p (users n) (caps n))
    (j : Fin (2^l n)) (seed : Coins p (b.bound n (l n))) :
    let t := probes a n
    let count := counter t
    count.answer = amplify a n ∧
    s.users.time n + s.caps.time n + a.boundGen.time n + count.time +
      runTime b t n (l n) j z ≤ time s a b l n ∧
    s.users.space n 0 + s.caps.space n 0 + a.boundGen.space n 0 + count.space +
      b.allocated n t (l n) ≤ space s a b l n := by
  intro t count
  rw [runTime_eq]
  obtain ⟨ans,ht,hs⟩ := counter_checked t
  obtain ⟨wt,ws⟩ := b.limits n t (l n) z j seed
  exact ⟨ans, Nat.add_le_add (Nat.add_le_add_left ht _) wt,
    Nat.add_le_add (Nat.add_le_add_left hs _) ws⟩

variable [∀ n, NeZero (users n)] [∀ n, NeZero (caps n)] [∀ n, Fintype (Setup p (users n))]

/-- The uniform generator for the instrumented presentation is an input.
Only the *local* refinement obligations and the usual game assumptions
remain. No setup, gate, amplification or circuit-size prices are inputs. -/
theorem familyCCA (ok : ∀ n, Corresponds a b base n)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℕ → ℝ)
    (fail : ∀ n, publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ n) :
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time s a b (fun _ => 0)) ∧ Poly (space s a b (fun _ => 0))) ∧
    (Poly (time s a b (amplify a)) ∧ Poly (space s a b (amplify a))) ∧
    ∀ n,
      let q := unaryValue a.boundGen n
      let t := q + q
      let L := 2^logWindow t
      let k := pass (unaryValue b.boundGen n)
      let test := b.fromMachine t n
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (binaryJoint μ base test k) ∧
      (∀ T pk, Source.Priced T (a.operations n) ((a.fromMachine n T).play pk)) ∧
      ∀ (l : ℕ → ℕ) z (j : Fin (2^l n)) (_seed : Coins p (b.bound n (l n))),
        setupTime s a n + runTime b t n (l n) j z ≤ time s a b l n ∧
        setupSpace s a n + b.allocated n t (l n) ≤ space s a b l n := by
  refine ⟨a.preservation s.polynomial.1, bounds s a b _ (Poly.const 1),
    bounds s a b _ (window_poly (probes_poly a)), ?_⟩
  intro n q t L k test
  refine ⟨generatedCCA a b μ base n (ok n) large (δ n) (fail n), generatedSource a n, ?_⟩
  intro l z j seed
  have ht : t = probes a n := by unfold t q probes; rw [unaryValue_eq]
  rw [ht,runTime_eq]
  have lim := b.limits n (probes a n) (l n) z j seed
  exact ⟨Nat.add_le_add_left lim.1 _,Nat.add_le_add_left lim.2 _⟩

end
end Frodo.Security.SeedOnly.UniformGate
