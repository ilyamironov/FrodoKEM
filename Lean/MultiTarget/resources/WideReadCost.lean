import WideReadKey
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

open Hardware QuantumSparseStorage.Reversible

def slotBudget (p : Profile) :=
  2*(PackedDetector.F p + 8*p.secBytes + p.saltBytes*8 + latchWidth p + PackedDetector.F p) + 11
def detectBudget (p : Profile) (w u c : ℕ) :=
  u*(u*c*(slotBudget p+1)+2) + (w+1)*2 + 4

variable (z : Packet p u c)

theorem slot_bound (i : Fin u) (j : Readout.Slot u c) :
    (atSlot z i j (w:=w)).size ≤ slotBudget p := by
  have d : (digestEq i j.1 (p:=p) (w:=w)).size ≤ PackedDetector.F p*2+1 :=
    equal_size _ _ (fun _ => rfl) (fun _ => rfl)
  have m : (messageEq (z.1.candidate j) (w:=w) (u:=u)).size ≤ 8*p.secBytes*2+1 :=
    equal_size _ _ (fun _ => rfl) (fun _ => rfl)
  have s : (saltEq (z.1.salt j) (w:=w) (u:=u)).size ≤ p.saltBytes*8*2+1 :=
    equal_size _ _ (fun _ => rfl) (fun _ => rfl)
  have q : (cipherEq (z.1.body j,z.1.salt j) (w:=w) (u:=u)).size ≤ latchWidth p*2+1 :=
    equal_size _ _ (fun _ => rfl) (fun _ => rfl)
  have a : (preEq (padded z j) (w:=w) (u:=u)).size ≤ PackedDetector.F p*2+1 :=
    equal_size _ _ (fun _ => rfl) (fun _ => rfl)
  simp only [atSlot,both,either,Packed.Mux,Expr.size,slotBudget]
  omega

theorem requests_bound :
    (requests z (w:=w)).size ≤ u*(u*c*(slotBudget p+1)+2) := by
  have h (i : Fin u) := disj_size (atSlot z (w:=w) i) (Readout.slots u c) (slot_bound z i)
  simp only [slot_count] at h
  unfold requests
  have ok := disj_size (I:=Pin p w u) (d:=u*c*(slotBudget p+1)+1)
    (fun i => both (.var (user i)) (disj (atSlot z i) (Readout.slots u c)))
    (List.finRange u) (by intro i; specialize h i; simp only [both,Expr.size]; omega)
  simpa using ok

theorem detector_size : (detector z (w:=w)).size ≤ detectBudget p w u c := by
  have h := disj_size (I:=Pin p w u) (d:=1)
    (fun i => both (.var (.inl (.inr (.inl i)))) (.var (workPin i)))
    (List.finRange (w+1)) (fun i => le_rfl)
  rw [List.length_finRange] at h
  have h' := requests_bound z (w:=w)
  simp only [detector,Packed.Mux,finalGate,both,eqBit,Expr.size,detectBudget] at h ⊢
  omega

def addressCost (p : Profile) (u : ℕ) := A p * (2*(u*2+1)+1)
def checkCost (p : Profile) (w u c : ℕ) := 2 * detectBudget p w u c + 1
def pinCount (p : Profile) (w u : ℕ) :=
  Packed.answerWidth p w u + (u*PackedDetector.F p + (PackedDetector.F p + (1+(1+(w+1)))))

theorem count (p : Profile) (w u : ℕ) : Fintype.card (Pin p w u) = pinCount p w u := by
  simp only [Pin,pinCount,Packed.EndPin,Packed.AddrPin,Packed.answerWidth,
    Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,latchWidth]

def query (p : Profile) (w u : ℕ) := single (address (p:=p) (w:=w) (u:=u))
def check (w : ℕ) := single (fun _ : Unit => detector z (w:=w))

theorem query_cost (p : Profile) (w u : ℕ) :
    (query p w u).gates ≤ 78 * addressCost p u ∧
    (query p w u).bits ≤ 3 * addressCost p u + 2 := by
  have sz : layerCost (address (p:=p) (w:=w) (u:=u)) ≤ addressCost p u :=
    Packed.cost_of_size _ (Fintype.card_fin _).le address_size
  rw [query,single_gates,single_bits]
  omega

theorem check_cost (w : ℕ) :
    (check z w).gates ≤ 78 * checkCost p w u c ∧
    (check z w).bits ≤ 3 * checkCost p w u c + 2 := by
  have sz : layerCost (fun _ : Unit => detector z (w:=w)) ≤ checkCost p w u c := by
    simpa [checkCost] using Packed.cost_of_size (fun _ : Unit => detector z (w:=w)) (m:=1) (Fintype.card_unit.le) (fun _ => detector_size z)
  rw [check,single_gates,single_bits]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
