import MatScheduleCost
import QGame
import QSetup

/-! Execution of the matrix-aware schedule uses a single machine for all
public setups. At fixed public inputs, setups giving the same matrices at
the registered seeds induce the same conditional output, including when
the underlying tagged table is conditioned on an arbitrary value. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open GHS25.Selector.Shift (Law)
variable {users caps work wires : ℕ → ℕ}

namespace Schedule
variable (b : Schedule p users caps wires)

def fromMachine (t n : ℕ) (A : Oracle p) (z : PublicData p (users n) (caps n)) :=
  let xs := serial b.readCache (b.prepare n A z)
  let out := (b.uniform.machine.run n xs (unaryValue b.boundGen n)).output
  (parse (wires n) out).compile t

theorem generated (n : ℕ) (A : Oracle p) (z : PublicData p (users n) (caps n)) :
    b.uniform.machine.emits n (serial b.readCache (b.prepare n A z)) (unaryValue b.boundGen n)
      (b.words n (b.prepare n A z)) := by
  rw [unaryValue_eq]
  exact b.uniform.generates n _

theorem fromMachine_eq (t n : ℕ) (A : Oracle p) :
    b.fromMachine t n A = b.code t n A := by
  funext z
  unfold fromMachine
  dsimp only
  rw [(b.generated n A z).2]
  rfl

def runTime (t n l j : ℕ) (A : Oracle p) (z : PublicData p (users n) (caps n)) :=
  let xs := serial b.readCache (b.prepare n A z)
  let out := (b.uniform.machine.run n xs (unaryValue b.boundGen n)).output
  b.startup n l + rate p t (wires n) + physical (wires n) t (b.bound n l) j out

theorem runTime_eq (t n l j : ℕ) (A : Oracle p) (z : PublicData p (users n) (caps n)) :
    b.runTime t n l j A z = b.elapsed n t l j A z := by
  unfold runTime
  dsimp only
  rw [(b.generated n A z).2]
  rfl

end Schedule

variable (s : Sizes users caps) (a : Source.Family p users work)
    (b : Schedule p users caps wires) {X : Type} [Fintype X]
    (μ : Law X) (base : X → Ietf.Primitives) [LinearOrder (Derive p)]

section
variable (n : ℕ) [NeZero (users n)] [NeZero (caps n)]

theorem Corresponds.at_input (ok : Corresponds a b base n) (x : X)
    (T : Table p) (z : Shared.Input p (users n) (caps n)) (mode : Public.Mode) :
    setupTest a caps n (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
    (fullMachine (b.code (probes a n) n (ofBase p (base x))) z).output T mode := by
  have e := Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ (ok x).parts)
  unfold setupTest
  rw [← e]
  rfl

theorem Corresponds.locality (ok : Corresponds a b base n) (x y : X)
    (T : Table p) (z : Shared.Input p (users n) (caps n)) (mode : Public.Mode)
    (same : ∀ i, ofBase p (base x) (z.keys i).seedA = ofBase p (base y) (z.keys i).seedA) :
    setupTest a caps n (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
    setupTest a caps n (base y) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode := by
  rw [Corresponds.at_input a b base n ok x T z mode,Corresponds.at_input a b base n ok y T z mode]
  unfold fullMachine Schedule.code
  rw [b.build_local n _ (ofBase p (base y)) _ same]

def win (x : X) (mode : Public.Mode) (bit : Bool) :=
  let q := unaryValue a.boundGen n
  let l := Nat.clog 2 (Meter.draws mode)
  let k := pass (unaryValue b.boundGen n)
  let test := b.fromMachine (q+q) n (ofBase p (base x))
  Hybrid.win (Public.branch (plainKeys p (base x) (users n) (caps n))
    (plainEnc p (base x)) (drawTest (binaryGuess test k l) mode) bit)

def advantage (mode : Public.Mode) :=
  |μ.avg fun x => win a b base n x mode true - win a b base n x mode false|

theorem win_eq (ok : Corresponds a b base n) (x : X) (mode : Public.Mode)
    (l : ℕ) (h : Meter.draws mode = 2^l) (bit : Bool) :
    win a b base n x mode bit = Source.Adaptive.branch a n (base x) (caps n) mode bit := by
  unfold win
  rw [h, Nat.clog_pow 2 _ (by decide)]
  dsimp only
  rw [unaryValue_eq,unaryValue_eq,Schedule.fromMachine_eq,binaryTest_eq _ _ l mode h]
  rw [Source.Adaptive.branch_eq]
  exact (short_eq _ _ (b.calls (probes a n) n (ofBase p (base x))) (base x) mode bit).trans
    (Shared.branch_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ (ok x).parts) mode bit)

theorem joint_eq (ok : Corresponds a b base n) (mode : Public.Mode)
    (l : ℕ) (h : Meter.draws mode = 2^l) :
    advantage a b μ base n mode = Source.Adaptive.advantage a n (caps n) μ base mode := by
  simp only [advantage,Source.Adaptive.advantage,fun x => win_eq a b base n ok x mode l h]

end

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

variable [∀ n, NeZero (users n)] [∀ n, NeZero (caps n)] [∀ n, Fintype (Setup p (users n))]

/-- Pointwise security and resource bounds with the schedule explicit. -/
theorem scheduleCCA (ok : ∀ n, Corresponds a b base n)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℕ → ℝ)
    (fail : ∀ n, publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ n) :
    ∀ n,
      let q := unaryValue a.boundGen n
      let t := q + q
      let L := 2^logWindow t
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (advantage a b μ base n) ∧
      ∀ (l : ℕ → ℕ) (A : Oracle p) z (j : Fin (2^l n)) (_seed : Coins p (b.bound n (l n))),
        setupTime s a n + b.runTime t n (l n) j A z ≤ time s a b l n ∧
        setupSpace s a n + b.allocated n t (l n) ≤ space s a b l n := by
  intro n q t L
  refine ⟨?_,?_⟩
  · unfold publicLoss Transport.price
    rw [joint_eq a b μ base n (ok n) .once 0 rfl,
        joint_eq a b μ base n (ok n) (.amplified _ _) (logWindow t) rfl]
    exact Source.Adaptive.compiledCCA a n (caps n) μ base large (δ n) (fail n)
  · intro l A z j seed
    have ht : t = probes a n := by unfold t q probes; rw [unaryValue_eq]
    rw [ht,Schedule.runTime_eq]
    have lim := b.limits n (probes a n) (l n) A z j seed
    exact ⟨Nat.add_le_add_left lim.1 _,Nat.add_le_add_left lim.2 _⟩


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
      publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
        publicLoss μ p base (users n) (caps n) q q L
          (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) (δ n)
          (advantage a b μ base n) ∧
      (∀ T pk, Source.Priced T (a.operations n) ((a.fromMachine n T).play pk)) ∧
      ∀ (l : ℕ → ℕ) (A : Oracle p) z (j : Fin (2^l n)) (_seed : Coins p (b.bound n (l n))),
        setupTime s a n + b.runTime t n (l n) j A z ≤ time s a b l n ∧
        setupSpace s a n + b.allocated n t (l n) ≤ space s a b l n := by
  refine ⟨a.preservation s.polynomial.1, bounds s a b _ (Poly.const 1),
    bounds s a b _ (window_poly (probes_poly a)), ?_⟩
  intro n
  have result := scheduleCCA s a b μ base ok large δ fail n
  exact ⟨result.1, generatedSource a n, result.2⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
