import WideReadLink
import CoherentGuard
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}
namespace Board
variable {q : ℕ}
open Structural.Control StructPort.Route Hardware
open BitRecord.Reply.Digest

theorem digest_no_shared (keys : Fin u → Pub p) (w : ℕ) :
    (block (Rows.code keys w)).weighted 0 1 0 = 0 := by
  let price (op : Op p (Rows.slots p u+(w+1))) := op.lower.weighted 0 1 0
  have eq (xs : List (Op p (Rows.slots p u+(w+1)))) :
      (block xs).weighted 0 1 0 = (xs.map price).sum := by
    induction xs with
    | nil => rfl
    | cons o xs ih => exact congrArg (price o + ·) ih
  rw [eq,Rows.charge keys w price 0 0 0 (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl),show price .privateHash = 0 by rfl]
  simp

theorem local_no_shared {m : ℕ} (xs : List (Local (Header p) m)) :
    (block (xs.map Op.localGate)).weighted 0 1 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + (block (xs.map Op.localGate)).weighted 0 1 0 = 0
    rw [ih]

theorem same_table (h : Tape p) (T U : Table p) (xs : List (Op p n))
    (hn : (block xs).weighted 0 1 0 = 0) :
    Assembly.gate h T (block xs) = Assembly.gate h U (block xs) := by
  apply Shared.Circuit.independent
  rw [Shared.Circuit.queries,Program.weighted_lower,hn]

variable (w u c q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (T U : Table p) (limit : ops.length ≤ q)
    {t : ℕ} (coin : Coins p t)

theorem concrete_independent :
    concrete w u c q k z idx ops T limit coin = concrete w u c q k z idx ops U limit coin := by
  have pre : (block (prepareOps w q k z idx ops limit)).weighted 0 1 0 = 0 := by
    rw [prepareOps,Placement.cat_calls,Placement.cat_calls,ctrlOps,Packed.gates,
      trOps,local_no_shared,local_no_shared,loader,BitSparse.Project.onBank,
      Placement.weighted_lift,digest_no_shared]
  unfold concrete physical full WideRead.run
  rw [same_table _ T U _ pre,same_table _ T U (prefixOps _) (local_no_shared _),
    same_table _ T U (suffixOps _) (local_no_shared _)]

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
