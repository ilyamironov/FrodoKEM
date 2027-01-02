import SynthFieldBudget
import SynthWrite

/-! Charges for the instantiated reply and history operations in finish and put.
These counts are for the selected operands. Coherent routing to the selected
program, preparation of the scan inputs and the scan itself are separate. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Records
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical SynthField
open QuantumSparseStorage.SlotGates
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k u c t : ℕ} (fee : ℕ)

def cost (a : Plan p n) := blockPhysical fee (Wide.emit a.ops)

variable (w q k : ℕ) (hk : need p w ≤ k) (le : d ≤ 2*q)

theorem reply (y : Field p) :
    cost fee (endpointPlan p w q k hk y) ≤ BitRecord.gateBound (1+8*p.secBytes)+1 := by
  rw [cost,(endpoint_price p w q k hk y fee).2]
  exact Nat.succ_le_succ (SynthField.resources p (tableWidth p (addressWidth p) (2*(q+q))) (2*q*entryWidth p w)
    (BitRecord.lit (m:=Source.Translate.width p w) (stamp (Classical.arbitrary _) y))
    (reply_room q hk) fee).1

theorem save (i : ℕ) :
    cost fee (savePlan p w q k hk le i) ≤ BitRecord.gateBound (entryWidth p w)+1 := by
  rw [cost,(save_price p w q k hk le i fee).2]
  apply Nat.succ_le_succ
  simp only [savePlan,SynthField.record]
  split
  · exact (BitRecord.reply_budget p w (addressWidth p) (2*(q+q))
      (Fin.castLE le ⟨i,by assumption⟩) (room q hk) fee).1
  · exact Nat.zero_le _

theorem select (i : ℕ) (a : Option (Derive p)) :
    cost fee (selectionPlan p w q k hk le i a) ≤ BitRecord.gateBound (entryWidth p w)+1 := by
  rw [cost,(selection_price p w q k hk le i a fee).2]
  apply Nat.succ_le_succ
  simp only [selectionPlan,SynthField.write]
  split
  · exact (BitRecord.resources p (Source.Translate.width p w)
      (tableWidth p (addressWidth p) (2*(q+q))) (constant p w (.inl (.inr a)))
      (Fin.castLE le ⟨i,by assumption⟩) (room q hk) fee).1
  · exact Nat.zero_le _

variable (z : Packet p u c) (coin : Coins p t)
open QuantumSparseStorage.SlotGates

def spent (dst : Val (addressWidth p) → Bool) : Pulse.Output p w u → ℕ
  | some (.response i ct x,_) =>
    Response.work z coin i ct x + cost fee (endpointPlan p w q k hk (endpoint z coin i ct x))
  | some (.restore r,_) => cost fee (endpointPlan p w q k hk r)
  | some (.saveReply,j) => cost fee (savePlan p w q k hk le j)
  | some (.select _ _,j) =>
    cost fee (selectionPlan p w q k hk le j (Packed.unselect (p:=p) (BitRecord.Select.resultBits dst)))
  | _ => 0

def limit (users field address rounds entry : ℕ) :=
  Response.limit users field address rounds + (BitRecord.gateBound (1+field)+1) +
    (BitRecord.gateBound entry + 1)

theorem spent_le (dst : Val (addressWidth p) → Bool) (o : Pulse.Output p w u) :
    spent fee w q k hk le z coin dst o ≤
      limit u (8*p.secBytes) (bits p) t (entryWidth p w) := by
  unfold limit
  rcases o with _|⟨op,j⟩
  · exact Nat.zero_le _
  cases op with
  | response i ct x =>
    have h := Response.charged z coin i ct x 0 0 0 _ fee (reply_room q hk) (endpoint z coin i ct x)
    exact le_trans (Nat.add_le_add ((Nat.le_add_right _ _).trans h)
      (reply fee w q k hk (endpoint z coin i ct x))) (Nat.le_add_right _ _)
  | restore y =>
    exact (reply fee w q k hk y).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | saveReply => exact (save fee w q k hk le j).trans (Nat.le_add_left _ _)
  | select i ct => exact (select fee w q k hk le j _).trans (Nat.le_add_left _ _)
  | _ => exact Nat.zero_le _

theorem polynomial {U F A D B : ℕ → ℕ} (hu : Poly U) (hf : Poly F) (ha : Poly A)
    (hd : Poly D) (hb : Poly B) :
    Poly (fun i => limit (U i) (F i) (A i) (D i) (B i)) :=
  let one := Poly.const 1
  ((Response.polynomial hu hf ha hd one).1.add ((record_poly (one.add hf)).add one)).add
    ((record_poly hb).add one)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Records
