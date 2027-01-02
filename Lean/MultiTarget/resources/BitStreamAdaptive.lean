import BitStreamBudget
import BitOutcome
import BitLegacy

/-! Full adaptive monitor. The existing five readers have a concrete binary
implementation. For new blocks we ask directly for a binary emitter, with
no typed finite control, and reuse the local column checks. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit BitBudget
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}

open QuantumPuncture.Rewind.Control.Structural
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open BitContract (Allowed ceiling)
variable {users caps work wires : ℕ → ℕ} (s : Sizes users caps)
  (a : Source.Family p users work) (b : Target p users caps wires)
  {X : Type} (base : X → Ietf.Primitives)

def time (l : ℕ → ℕ) (n : ℕ) :=
  setupTime s a n + b.time n (probes a n) (l n)

def space (l : ℕ → ℕ) (n : ℕ) :=
  setupSpace s a n + b.space n (probes a n) (l n)

theorem bounds (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    Poly (time s a b l) ∧ Poly (space s a b l) := by
  obtain ⟨hu,hc⟩ := s.polynomial
  obtain ⟨ht,hs⟩ := b.preservation hu hc (probes_poly a) h
  have z := Poly.const 0
  have gen := (s.users.polynomial.add s.caps.polynomial).add a.boundGen.polynomial
  have mem := ((s.users.space_poly z).add (s.caps.space_poly z)).add (a.boundGen.space_poly z)
  exact ⟨(gen.add (windowTicks_poly (probes_poly a))).add ht,
    (mem.add (windowSpace_poly (probes_poly a))).add hs⟩

variable [LinearOrder (Derive p)] [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]

section Full
open Routed.Joint.Switch

def legacy := Target.convert (Focus.monitor a s)

theorem preservation (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    (∀ i, Corresponds a base i (legacy s a)) ∧
    Poly (time s a (legacy s a) l) ∧ Poly (space s a (legacy s a) l) :=
  ⟨fun i => convert_corresponds a base i _ ((Focus.preservation a s base).1 i),
    bounds s a _ l h⟩

theorem legacy_output (i : ℕ) (x : X) (T : Table p) (v : Shared.Input p (users i) (caps i))
    (mode : Public.Mode) :
    let m := legacy s a
    setupTest a caps i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (m.code (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
      setupTime s a i + m.runTime (probes a i) i l j A z ≤ time s a m (fun _ => l) i ∧
      setupSpace s a i + m.allocated i (probes a i) l ≤ space s a m (fun _ => l) i := by
  intro m
  refine ⟨output_eq a base i m ((preservation s a base (fun _ => 0) (Poly.const 1)).1 i)
    x T v mode,?_⟩
  intro l A z j seed
  obtain ⟨ht,hs⟩ := m.limits i (probes a i) l A z j seed
  exact ⟨Nat.add_le_add_left ht _,Nat.add_le_add_left hs _⟩

theorem legacy_floor (i : ℕ) (A : Oracle p) (z : PublicData p (users i) (caps i))
    (h : Tape p) :
    (Demand.Binary.stride p+1) * (2*BitContract.privateCount p) ≤
      10*(legacy s a).output.time i + (Demand.Binary.stride p+1)*7 := by
  have le := Nat.mul_le_mul_left (Demand.Binary.stride p+1)
    (BitContract.printer_lower a s i A z h)
  rw [Nat.mul_add, Nat.mul_left_comm _ 10] at le
  exact le

end Full

variable (pieces : Routed.Blocks p users caps wires)

structure Printer where
  print : Uniform (fun _ => serial true) (fun i z => Demand.Binary.encode (Routed.words a pieces i z))
  width : Uniform (fun _ (_ : Unit) => []) (fun i _ => List.replicate (wires i) true)
  ticks : ℕ → ℕ
  limit : Uniform (fun _ (_ : Unit) => []) (fun i _ => List.replicate (ticks i) true)
  fit : ∀ i z, (Routed.words a pieces i z).length ≤ ticks i

def target (g : Printer a pieces) : Target p users caps wires :=
  ⟨true,Routed.words a pieces,g.print,g.width,g.ticks,g.limit,g.fit⟩

theorem corresponds (g : Printer a pieces) (i : ℕ) (ok : Routed.Checked a pieces base i) :
    Corresponds a base i (target a pieces g) := by
  intro x v s aux body m
  dsimp only
  rw [Target.build_eq]
  exact Routed.columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Source.Adaptive.timed_generated a i (caps i) _ _ _) (ok x v s aux body m)

open BitSparse
variable (cx : Address (Derive p) (addressWidth p))
  {scratch : ℕ → ℕ} (out : Output p users caps work scratch a)
  (printer : Printer a (BitSparse.blocks a out)) (cs : List ℕ)

theorem sparse_output (i : ℕ) (checks : CorrectAt cx a out i)
    (costs : Machines s a (target a (BitSparse.blocks a out) printer) cs i)
    (x : X) (T : Table p) (v : Shared.Input p (users i) (caps i)) (mode : Public.Mode) :
    let m := target a (BitSparse.blocks a out) printer
    let budget := ceiling (caps:=caps) a (allowance cs) i
    setupTest a caps i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (m.code (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l, Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
      setupTime s a i + m.runTime (probes a i) i l j A z ≤ budget.time ∧
      setupSpace s a i + m.allocated i (probes a i) l ≤ budget.space :=
  ⟨output_eq a base i _ (corresponds a base _ printer i (BitSparse.checked cx a out base i checks))
    x T v mode,fun l => execution s a _ _ i l (of_machines s a _ cs i costs)⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
