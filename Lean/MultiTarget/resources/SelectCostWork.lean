import SelectCost
import SelectCostBound

/-! Price the same public suffix that realizes the scan. The two traversals
can see different inputs across the intervening history transposition.
The shared expansion charge is counted once across both cost models. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.SelectCost
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical
open Coherent Coherent.Synth
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c d t : ℕ} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c]
variable (cx : Address (Derive p) (addressWidth p)) (w q k l n : ℕ) (le : d ≤ 2*q)
    (z : Packet p u c) (hk : SynthField.need p w ≤ k) (coin : Coins p t) (T : Table p)
local notation "prog" => program cx w q k l n le z hk
local notation "code" => seeded cx w q k l n le z hk coin
local notation "S" => Stack p w u q k l
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)
local notation "work" => probeWork cx w q k l coin T z

/-- Replace the single local leaf introduced by each lowered private
lookup by the actual number of Horner gates for that lookup. -/
theorem repriced (x y g : ℕ) (a : Fin (4*u) → Figure5QuantumCPA.Addr p)
    (b : Fin (4*u) → Bits (p.secBytes*8)) :
    (code).charge x y + (∑ i, (WidePort.machine coin (privateAddr p (a i)) (b i)).2)*g -
      4*u*y = (prog).weighted (readGates p t*g) x y := by
  rw [seeded,Program.weighted_lower,private_work,Nat.mul_assoc (4*u)]
  have h := FreeDetect.weighted prog (readGates p t*g) x y
  rw [calls] at h
  omega

def history (fee : ℕ) (dst : D) : Pulse.Output p w u → ℕ
  | some (.select _ _,j) =>
    Records.cost fee (SynthField.selectionPlan p w q k hk le j
      (Packed.unselect (p:=p) (BitRecord.Select.resultBits dst)))
  | _ => 0

omit [LinearOrder (Derive p)] [NeZero u] in
/-- The charged plan is exactly the one run by the selected branch. Its
physical charge is independent of the private and shared oracle fees. -/
theorem history_plan (fee : ℕ) (dst : D) (i : Fin u) (ct : Source.Cipher p) (j : ℕ) :
    let o : Pulse.Output p w u := some (.select i ct,j)
    let a := Packed.unselect (p:=p) (BitRecord.Select.resultBits dst)
    let plan := SynthField.selectionPlan p w q k hk le j a
    Coherent.Synth.put w q k l le hk dst o = (plan.circuit l).run (dummy p) ∧
      (plan.circuit l).queries = 0 ∧
      (Wide.emit plan.ops).length ≤ BitRecord.gateBound (entryWidth p w) ∧
      history w q k le hk fee dst o = plan.ops.length+1 := by
  intro o a plan
  exact ⟨rfl,plan.queries l,SynthField.selection_price p w q k hk le j a fee⟩

omit [LinearOrder (Derive p)] [NeZero u] in
theorem history_le (fee : ℕ) (dst : D) (o : Pulse.Output p w u) :
    history w q k le hk fee dst o ≤ BitRecord.gateBound (entryWidth p w)+1 := by
  rcases o with _|⟨op,j⟩
  · exact Nat.zero_le _
  cases op with
  | select i ct => exact Records.select fee w q k hk le j _
  | _ => exact Nat.zero_le _

/-- One execution, charged for its actual decoded instruction. -/
def spent (x y g : ℕ) (before after : S) (dst dst' : D) :=
  Shadow.setup p t*g + (prog).weighted (readGates p t*g) x y +
    (work before dst + work after dst')*g +
    history w q k le hk t dst (dec before.1)*g

theorem charged (x y g : ℕ) (before after : S) (dst dst' : D) :
    spent cx w q k l n le z hk coin T x y g before after dst dst' ≤
      time p w u q t x y g := by
  have probe := scan_time_pair cx w q k l le coin T z hk before after dst dst' x g
  rw [scan_queries] at probe
  have priv : 4*u*(readGates p t*g) ≤ 4*u*(queryWork t (bits p)*g) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hash_cost p t))
  have save := history_le w q k le hk t dst (dec before.1)
  rw [spent,price,time]
  apply Nat.add_le_add _ (Nat.mul_le_mul_right g save)
  rw [Nat.add_right_comm (4*u*_) (4*M*x),←Nat.add_assoc (Shadow.setup p t*g),
    Nat.add_assoc _ (4*M*x)]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right priv _) _) probe

end
end Frodo.Security.SeedOnly.UniformGate.Free.SelectCost
