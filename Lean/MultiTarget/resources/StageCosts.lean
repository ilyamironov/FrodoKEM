import StageChecked

/-! Bounds for the complete emitted instruction stream, parsing, setup,
registered matrix reads, and primitive execution including Horner workspace.
This section charges the stream as data. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

open Routed
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
  (caps K R : ℕ → ℕ)

def blockBudget (n : ℕ) :=
  MatrixOracle.Circuit.bootBound p (MatrixOracle.slots p) + R n + testTime a n (caps n)

def tokenBudget (n : ℕ) :=
  tokens (width a n (K n)) (depth a n) (probes a n) (blockBudget a caps R n)

def callBudget (l : ℕ → ℕ) (n : ℕ) :=
  calls (width a n (K n)) (depth a n) (probes a n) (blockBudget a caps R n) (l n)

/-- Input storage and preprocessing shared by the two modes. -/
def packetBudget (p : Profile) (users caps : ℕ → ℕ) (n : ℕ) :=
  inputSize p (users n) (caps n) + users n * (p.n*(p.n*p.d)) + users n*caps n +
  drawBits p (users n) (caps n) + (Figure5LimitedEncoding.bits p)^3 + 1 + addressBits p

variable (sz : Sizes users caps) (l : ℕ → ℕ)
def elapsed (n : ℕ) :=
  setupTime sz a n + packetBudget p users caps n + users n*p.n*rowPrice p +
    Routed.elapsed p (width a n (K n)) (depth a n) (probes a n) (blockBudget a caps R n) (l n)

def space (n : ℕ) :=
  setupSpace sz a n + packetBudget p users caps n +
    Routed.space p (width a n (K n)) (depth a n) (probes a n) (blockBudget a caps R n) (l n)

theorem block_poly (hu : Poly users) (hc : Poly caps) (hr : Poly R) :
    Poly (blockBudget a caps R) :=
  ((Poly.const _).add hr).add (test_poly a hu hc).2

theorem width_poly (hk : Poly K) : Poly fun n => width a n (K n) :=
  Joint.wires_poly p a.width_poly a.uniform.polynomial hk

theorem token_poly (hu : Poly users) (hc : Poly caps) (hk : Poly K) (hr : Poly R) :
    Poly (tokenBudget a caps K R) :=
  tokens_poly (width_poly a K hk) (depth_poly a) (probes_poly a) (block_poly a caps R hu hc hr)

theorem packet_poly (p : Profile) (users caps : ℕ → ℕ) (hu : Poly users) (hc : Poly caps) : Poly (packetBudget p users caps) :=
  ((((((inputSize_poly p hu hc).add (hu.mul (Poly.const _))).add (hu.mul hc)).add
    (drawBits_poly p hu hc)).add (Poly.const _)).add (Poly.const 1)).add (Poly.const _)

theorem primitives (hk : Poly K) (hr : Poly R) (hl : Poly fun n => 2^l n) :
    Poly (elapsed a caps K R sz l) ∧ Poly (space a caps K R sz l) := by
  obtain ⟨u,c⟩ := sz.polynomial
  obtain ⟨ht,hs⟩ := Routed.polynomial p (width_poly a K hk) (depth_poly a)
    (probes_poly a) (block_poly a caps R u c hr) hl
  have z := Poly.const 0
  have gen := (sz.users.polynomial.add sz.caps.polynomial).add a.boundGen.polynomial
  have mem := ((sz.users.space_poly z).add (sz.caps.space_poly z)).add (a.boundGen.space_poly z)
  have bank := packet_poly p users caps u c
  exact ⟨((((gen.add (windowTicks_poly (probes_poly a))).add bank).add
      ((u.mul (Poly.const p.n)).mul (Poly.const (rowPrice p)))).add ht),
    ((mem.add (windowSpace_poly (probes_poly a))).add bank).add hs⟩

theorem both (hk : Poly K) (hr : Poly R) :
    (Poly (elapsed a caps K R sz (fun _ => 0)) ∧ Poly (space a caps K R sz (fun _ => 0))) ∧
    (Poly (elapsed a caps K R sz (amplify a)) ∧ Poly (space a caps K R sz (amplify a))) :=
  ⟨primitives a caps K R sz _ hk hr (Poly.const 1),
    primitives a caps K R sz (amplify a) hk hr (window_poly (probes_poly a))⟩

variable [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
  (HK : ∀ n, need a n (caps n) ≤ K n)
  (S : ∀ n, Steps a n (caps n) (K n))

def BoundedSteps :=
  ∀ n z b i, i < depth a n → (S n z b i).length ≤ R n

variable (bound : BoundedSteps a caps K R S)
    (n : ℕ) (z : Packet p (users n) (caps n))

include bound

theorem sized :
    Sized (blocks a caps K HK S n z) (depth a n) (probes a n) (blockBudget a caps R n) := by
  constructor
  · exact (Joint.launch_length _ _).trans (by unfold blockBudget; omega)
  · intro b i hi
    exact (bound n z b i hi).trans (by unfold blockBudget; omega)
  · intro i
    exact (tests_length a n (caps n) z i (K n) (HK n)).trans (Nat.le_add_left _ _)

theorem stream_bound :
    (stream a n (caps n) (K n) (HK n) (S n) z).length ≤ tokenBudget a caps K R n :=
  emit_size _ (sized a caps K R HK S bound n z)

attribute [local irreducible] stream in
theorem parse_charge :
    let xs := stream a n (caps n) (K n) (HK n) (S n) z
    let r := ingest (tokenBudget a caps K R n) xs ({} : Reader p (width a n (K n)))
    r.1.script = parse (width a n (K n)) xs ∧
      r.2 ≤ bootCost p (width a n (K n)) (depth a n) (probes a n) (blockBudget a caps R n) (l n) := by
  dsimp only
  simp only [ingest_exact,parse,true_and]
  exact (Nat.mul_le_mul_right (4*slot p (width a n (K n)) (tokenBudget a caps K R n)) (stream_bound a caps K R HK S bound n z)).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem charged (A : MatrixOracle.Oracle p) (v : Wire.PublicData p (users n) (caps n))
    (j : Fin (2^l n)) (seed : Coins p (callBudget a caps K R l n)) :
    let w := width a n (K n)
    let t := probes a n
    let r := blockBudget a caps R n
    let xs := stream a n (caps n) (K n) (HK n) (S n) (v,MatrixOracle.registered A v.keys)
    (setupTime sz a n + packetBudget p users caps n + (Port.fill A v.keys).gates +
        (bootCost p w (depth a n) t r (l n) + rate p t w +
          physical w t (callBudget a caps K R l n) j.val xs) ≤ elapsed a caps K R sz l n) ∧
    (setupSpace sz a n + packetBudget p users caps n + memory p w (depth a n) t r (l n) ≤
      space a caps K R sz l n) := by
  intro w t r xs
  obtain ⟨b,s⟩ := run_bound _ (sized a caps K R HK S bound n (v,MatrixOracle.registered A v.keys))
    j seed
  rw [(Port.fill_cost A v.keys).1]
  exact ⟨Nat.add_le_add_left b _,Nat.add_le_add_left s _⟩

end
end Frodo.Security.SeedOnly.UniformGate.Stage
