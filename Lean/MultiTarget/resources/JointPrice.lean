import JointProgram
import JointBoard
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Figure5LimitedEncoding (bits)

/-- Price every *unmerged* fixed operation. In particular the three local
operations per transaction are not free. -/
def extraTime (p : Profile) (w q t y : ℕ) :=
  (prefixFixed p w q + 36)*y + (20*queryWork t (bits p) + 4*(6*(8*p.seedSEBytes)+1))

namespace Item
variable {p : Profile} {w : ℕ} {K : Type} [Fintype K]

def localCount (xs : List (Item K)) := xs.length - (calls xs).length

def price (p : Profile) (w t y : ℕ) (xs : List (Item K)) :=
  localCount xs * y + fee ((call p w true).price t) ((call p w false).price t) (calls xs)

theorem fee_tags (v x : ℕ) : fee v x tags = 20*v + 4*x := by
  simp only [fee,tags,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    smul_eq_mul,ite_true,Bool.false_eq_true,ite_false]
  exact Nat.add_comm _ _

theorem fee_bound (p : Profile) (w t : ℕ) :
    fee ((call p w true).price t) ((call p w false).price t) tags ≤
      20*queryWork t (bits p) + 4*(6*(8*p.seedSEBytes)+1) := by
  rw [fee_tags]
  exact Nat.add_le_add (Nat.mul_le_mul_left 20 (hash_cost p t)) le_rfl

theorem weigh_logical (us : List (Unitary (Reg p (w+1)))) (v x : ℕ) :
    (execute AddressWire.run (weave us tags)).weighted v x 0 = 20*v + 4*x := by
  rw [← fee_tags, weigh us tags AddressWire.run v x v x]
  · change v + 0 = v
    exact Nat.add_zero _
  · change x + 0 = x
    exact Nat.add_zero _

theorem weigh_seeded (us : List (Unitary (Reg p (w+1)))) {t : ℕ} (c : Coins p t) (v x : ℕ) :
    (execute (AddressWire.seeded c) (weave us tags)).weighted v x 0 = 4*x := by
  rw [weigh us tags (AddressWire.seeded c) v x 0 x,fee_tags,Nat.mul_zero,Nat.zero_add]
  · rfl
  · change x + 0 = x
    exact Nat.add_zero _
end Item


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
