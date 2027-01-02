import RoutePinsDef

/-! A single three-input gate suffices for every fixed-profile pin
after the two instruction controls have been supplied. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile}

private theorem tag_size {a b : Line p} {dig : Fin (8*p.secBytes) → Line p}
    {s : Fin (8*p.saltBytes) → Line p} (ha : a.size ≤ 1) (hb : b.size ≤ 1)
    (hd : ∀ i, (dig i).size ≤ 1) (hs : ∀ i, (s i).size ≤ 1) (i : Fin (RowCheck.tagWidth p)) :
    (tagExpr a b dig s i).size ≤ 1 := by
  unfold tagExpr
  refine Fin.addCases (m:=1) (n:=1+(8*p.secBytes+8*p.saltBytes)) ?_ ?_ i
  · intro j; rw [Fin.addCases_left]; exact ha
  · intro j; rw [Fin.addCases_right]
    refine Fin.addCases (m:=1) (n:=8*p.secBytes+8*p.saltBytes) ?_ ?_ j
    · intro k; rw [Fin.addCases_left]; exact hb
    · intro k; rw [Fin.addCases_right]
      refine Fin.addCases (m:=8*p.secBytes) (n:=8*p.saltBytes) ?_ ?_ k
      · intro l; rw [Fin.addCases_left]; exact hd l
      · intro l; rw [Fin.addCases_right]; exact hs l

private theorem octet_size {n : ℕ} {f : Fin (8*n) → Line p} (hf : ∀ i, (f i).size ≤ 1)
    (a : ℕ) (b : Fin 8) : (octet f a b).size ≤ 1 := by
  unfold octet
  split
  · exact hf _
  · exact Nat.zero_le _

theorem pinExpr_size (p : Profile) (k : Pin p) : (pinExpr p k).size ≤ 1 := by
  cases k <;> rw [pinExpr]
  · exact Nat.zero_le _
  · exact tag_size (Nat.zero_le _) (Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => le_rfl) _
  · exact tag_size (Nat.zero_le _) le_rfl (fun _ => le_rfl) (fun _ => le_rfl) _
  · exact Nat.zero_le _
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_rfl
  · exact le_rfl
  · exact octet_size (f:=rowMessage p) (fun _ => le_rfl) _ _
  · unfold leWord
    split <;> apply octet_size <;> intro <;> exact Nat.zero_le _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
