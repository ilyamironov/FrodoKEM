import QLower

/-! Generate the adaptive controller from the actual output tape. The
monitor takes its initial state, slots and probe order from this code.
Probe and height bounds come from the source clock. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
open Games Rewind SHAKEMatrix
open Frodo.Security.SeedOnly.Wire
open QuantumDecapInstrument.Sequence
variable {users work : ℕ → ℕ} (a : Family p users work) (n : ℕ)
variable [NeZero (users n)]

/-- No expansion or digest table is available at generation time. -/
def layers (pubs : Fin (users n) → Pub p) :=
  compile (work n) (users n)
    (a.uniform.machine.run n (sourceInput pubs) (unaryValue a.boundGen n)).output

def program (c : ℕ) (pubs : Fin (users n) → Pub p) (T : Table p) (g : G₁ p) :
    Target p (work n) (users n) c :=
  execute T g (layers a n pubs) (Compact.bits (start p (work n) (users n))) Hist.empty

theorem generated (c : ℕ) (pubs : Fin (users n) → Pub p) (T : Table p) (g : G₁ p) :
    program a n c pubs T g =
      Wire.emit g (Parallel.compile ((a.strategy n T).play pubs)) Hist.empty := by
  unfold program layers
  rw [(a.generated n pubs).2,execute_eq]
  rfl

theorem generated_size (pubs : Fin (users n) → Pub p) :
    (layers a n pubs).length ≤ a.uniform.time n ∧
    size (layers a n pubs) ≤ a.uniform.time n * perLayer p (work n) (users n) := by
  unfold layers
  rw [(a.generated n pubs).2,size_exact]
  exact ⟨by simpa [compile] using a.uniform.length n pubs,
    Nat.mul_le_mul_right _ (a.uniform.length n pubs)⟩

theorem size_poly (hu : Poly users) :
    Poly (fun k => a.uniform.time k * perLayer p (work k) (users k)) := by
  have s := ((((((Poly.const 3).mul (a.width_poly.add (Poly.const 1))).add hu).add
    (Poly.const (replyWidth p))).add (Poly.const 1)).add (Poly.const (latchWidth p)))
  exact a.uniform.polynomial.mul ((Poly.const 1).add ((Poly.const 2).mul s))

theorem paired (c : ℕ) (pubs : Fin (users n) → Pub p) (T : Table p) (g : G₁ p) :
    Transport.Paired (program a n c pubs T g) := by
  rw [generated]
  exact parallel_paired _ _ _

variable [LinearOrder (Derive p)] (base : Ietf.Primitives) (cap : ℕ) [NeZero cap]

include base in
theorem bounded (pubs : Fin (users n) → Pub p) (T : Table p) (g : G₁ p) :
    let q := a.uniform.time n
    Bounded (program a n cap pubs T g) Finset.univ q q q := by
  rw [generated]
  exact parallel_bound (cfg (u:=users n) base cap (Classical.arbitrary _,T,g)) _ _ _ _ (a.fit n T pubs)

local notation "J" => GHS5.Slot (users n) cap
local notation "Coins" => Exchange.Coins J (Field p) (Field p) (Salt p) (Body p)

def test (v : J → Rich p) : Signed.Test J (Field p) (Salt p) Coins (Body p) :=
  let pubs : Fin (users n) → Pub p := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let fb := fun i => (v (i,0)).2.2.2
  let dig := g ∘ pubs
  let enc := fun x => (pke p (primitives p base T)).encrypt (pubs (Frodo.Security.SeedOnly.Wire.digestOwner p dig x))
  Transport.readout dig fb enc TwoMarks.pad (program a n cap pubs T g)
    ((a.strategy n T).initial pubs) ((a.strategy n T).unit pubs) (paired a n cap pubs T g)
    (bounded a n base cap pubs T g)

theorem test_eq :
    let q := a.uniform.time n
    test a n base cap = publicTest base (a.strategy n) cap q q q (a.fit n) := by
  intro q
  funext v
  simp only [test,publicTest,tester]
  congr 1
  exact generated a n cap _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
