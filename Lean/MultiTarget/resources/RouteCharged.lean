import RoutePoint
import RouteGame

/-! The machine that generates the structural tape is charged for every
token, including the space occupied by its actual output at halt. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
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
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    {caps width : ℕ → ℕ} (sz : Sizes users caps) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]

variable (b : MatrixOracle.Schedule p users caps width)

def haltSpace (b : MatrixOracle.Schedule p users caps width) (n : ℕ)
    (z : Packet p (users n) (caps n)) :=
  (b.uniform.machine.run n (MatrixOracle.serial b.readCache z) (unaryValue b.boundGen n)).space

theorem token_floor (z : Packet p (users n) (caps n)) :
    (b.words n z).length ≤ haltSpace b n z ∧ haltSpace b n z ≤ b.bank n := by
  unfold haltSpace
  rw [unaryValue_eq]
  constructor
  · rw [← (b.uniform.generates n z).2]
    simp only [UniformCircuit.Config.output,List.length_reverse,UniformCircuit.Config.space,Nat.add_mul,one_mul]
    omega
  · have h := b.uniform.space_bound n z (MatrixOracle.serial_exact _ _).le le_rfl
    exact h.trans (by unfold MatrixOracle.Schedule.bank MatrixOracle.Schedule.inputLen; omega)

theorem prices (l : ℕ → ℕ) (z : Packet p (users n) (caps n)) :
    (b.words n z).length ≤ MatrixOracle.time sz a b l n ∧
    (b.words n z).length ≤ MatrixOracle.space sz a b l n := by
  constructor
  · have h := b.uniform.length n z
    unfold MatrixOracle.time MatrixOracle.Schedule.time MatrixOracle.Schedule.startup
      MatrixOracle.Schedule.frontend
    omega
  · have h := (token_floor n b z).1.trans (token_floor n b z).2
    unfold MatrixOracle.space MatrixOracle.Schedule.space MatrixOracle.Schedule.memory
    omega

theorem charged (l : ℕ → ℕ) (A : Oracle p) (z : PublicData p (users n) (caps n))
    (j : Fin (2^l n)) (seed : Coins p ((atSize a sz n).bound n (l n))) :
    let r := atSize a sz n
    setupTime sz a n + r.runTime (probes a n) n (l n) j A z ≤ MatrixOracle.time sz a r l n ∧
      setupSpace sz a n + r.allocated n (probes a n) (l n) ≤ MatrixOracle.space sz a r l n := by
  intro r
  have ok := r.limits n (probes a n) (l n) A z j seed
  rw [MatrixOracle.Schedule.runTime_eq]
  exact ⟨Nat.add_le_add_left ok.1 _,Nat.add_le_add_left ok.2 _⟩

theorem actual (A : Oracle p) :
    (atSize a sz n).fromMachine (probes a n) n A = execute a n (caps n) A := by
  rw [MatrixOracle.Schedule.fromMachine_eq]
  funext z
  unfold MatrixOracle.Schedule.code
  rw [built]
  rfl

theorem actual_queries (A : Oracle p) (v : PublicData p (users n) (caps n)) (h : Tape p) :
    let D := (atSize a sz n).fromMachine (probes a n) n A v
    (Port.fill A v.keys).gates = users n*p.n*rowPrice p ∧
    (D.program.lower h).queries = MatrixOracle.Circuit.expansionReads p ∧
    D.program.calls = MatrixOracle.Circuit.privateReads p := by
  rw [actual]
  exact queryCount a n (caps n) A v h

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
