import BitSparseDemand
import BitStage

/-! # Projected launch with an adaptive predicate

Run the same four-wire digest or derivation test while preserving all
previously requested oracle bits. The shifted test also works without a
launch on any state with the specified header and clean control bits.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Project
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open MatrixOracle PrivateCoins Assembly RewindAmplify Stage
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a : ℕ} (e : Fin a → Fetch.Location p)
    (h : Tape p) (T : Table p) (key : Stage.LoadKey p)

theorem shifted (s : Bits a) (z : Bool) :
    Fetch.Pull h T (onBank (w:=3) a (Stage.Direct.code key))
      (Fetch.view p a 3 (s,Stage.Direct.state p false false z))
      (Fetch.view p a 3 (s,Stage.Direct.state p false false
        (Stage.Direct.toggle (Stage.loadValue h key) z))) :=
  pull (w:=3) s (Stage.Direct.clean key z)

theorem shifted_budget (a tariff : ℕ) :
    let xs := onBank (w:=3) a (Stage.Direct.code key)
    xs.length = 9*Stage.Direct.repeats key + Stage.Direct.extra key ∧
    blockPhysical tariff xs = Stage.Direct.repeats key *
      Stage.Direct.rowGates (portWidth p) ((Op.privateHash (p:=p) (w:=4)).physical tariff) +
      Stage.Direct.extra key + 1 := by
  dsimp only
  rw [onBank,Placement.length_lift,Placement.physical_lift]
  exact ⟨Stage.Direct.instructions key,Stage.Direct.physical key tariff⟩

def test := program (w:=3) e (Stage.Direct.code key)

theorem tested :
    Fetch.Pull h T (test e key) (initial p (a+3+1))
      (Fetch.view p a 3 (Fetch.bit h T ∘ e,Stage.Direct.state p false false
        (Stage.loadValue h key))) := by
  have init : Stage.Direct.state p false false false = initial p 4 := by
    change ((initial p 0).1,Stage.Direct.work false false false) = _
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have ok := shifted h T key (Fetch.bit h T ∘ e) false
  have same : Stage.Direct.toggle (Stage.loadValue h key) false = Stage.loadValue h key := by
    cases Stage.loadValue h key <;> rfl
  rw [init,same] at ok
  exact (Demand.loaded e 3 h T).next ok

theorem test_parsed :
    let script := parse (a+3) (Placement.tokens (test e key))
    prepared (gate h T script.boot) (initial p _) =
      Loader.vector (Fetch.view p a 3 (Fetch.bit h T ∘ e,Stage.Direct.state p false false
        (Stage.loadValue h key))) := by
  dsimp only
  rw [Placement.parsed]
  exact (tested e h T key).start

theorem test_price (tariff : ℕ) :
    let q := queryWork tariff (Figure5LimitedEncoding.bits p)
    (Placement.tokens (test e key)).length ≤ (3*(a+3)+6)*(9*a+37+1) ∧
    blockPhysical tariff (test e key) ≤ setup a (portWidth p) (Figure5LimitedEncoding.bits p) tariff +
      (4*Stage.Direct.rowGates (portWidth p) q + 2) := by
  intro q
  have bound : (Stage.Direct.code key).length ≤ 37 := by
    rw [Stage.Direct.instructions]
    rcases key with (_|⟨_,_⟩)|⟨_,_,_,_,_⟩
    · rename_i b
      cases b <;> simp [Stage.Direct.repeats,Stage.Direct.extra]
    · simp [Stage.Direct.repeats,Stage.Direct.extra]
    · simp [Stage.Direct.repeats,Stage.Direct.extra]
  obtain ⟨size,time⟩ := priced (w:=3) e (Stage.Direct.code key) tariff
  exact ⟨size.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_left bound _))),
    time.trans (Nat.add_le_add_left (Stage.Direct.primitive_bound key tariff) _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Project
