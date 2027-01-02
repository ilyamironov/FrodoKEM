import BitShortRowsCheck
import DirectPrinterPhysical

/-! Exact primitive costs of the reconstructed loader in the existing
token-reader model. The pass has no probes. It pays for a boot
identity, two tail identities, the flag operation, a phase and two
more identities. The reflection term uses the actual initial word. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumLimitedBitCost

def perUser (p : Profile) (d : ℕ) :=
  field p + (2*localRate (portWidth p)+4) +
    2*(2*reversibleGates (Figure5LimitedEncoding.basis p) (2*d) + p.secBytes*8)

def primitives (p : Profile) (u w d j : ℕ) :=
  let y := binary p (Rows.slots p u+w+1) (initial p (Rows.slots p u+w+1))
  (2*j+1)*(u*perUser p d+12) + j*(6+reflectionCost _ y)

def ceiling (p : Profile) (u w d j : ℕ) :=
  (2*j+1)*(u*(field p + (2*localRate (portWidth p)+4) +
    2*queryWork d (Figure5LimitedEncoding.bits p))+12) +
    j*(6*(portWidth p+(Rows.slots p u+w+1))+12)

variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p) (w d t j : ℕ)

theorem loader_exact :
    blockPhysical d (Rows.code keys w) = u*perUser p d+1 := by
  rw [blockPhysical,Rows.charge keys w _ 1 (localRate (portWidth p)) 1
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl),Nat.mul_one,Nat.mul_one]
  rfl

theorem physical_exact :
    physical (Rows.slots p u+w) t d j (Rows.tape keys w) = primitives p u w d j := by
  rw [Rows.tape,StructPort.stream,Assembler.physical_emit]
  have empty : blockPhysical d (p:=p) (w:=Rows.slots p u+w+1) [] = 1 := rfl
  simp only [Assembler.Listing.passGates,loader_exact,List.map_nil,List.length_nil,
    List.sum_nil,empty,primitives]
  rfl

theorem primitives_le (p : Profile) (u : ℕ) :
    primitives p u w d j ≤ ceiling p u w d j := by
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (UniformGate.hash_cost p d)) _)) _)) (Nat.mul_le_mul_left _ ?_)
  have h := reflection_bound (binary p (Rows.slots p u+w+1) (initial p (Rows.slots p u+w+1)))
  omega

theorem measured_physical (plus : Bool) (n : ℕ) {c : ℕ}
    (cache : Bool) (z : Packet p (users plus n) c) :
    let u := users plus n
    match expanded p u w (output plus n cache z) with
    | none => False
    | some xs =>
      physical (Rows.slots p u+w) t d j xs = primitives p u w d j ∧
      physical (Rows.slots p u+w) t d j xs ≤ ceiling p u w d j := by
  rw [printed]
  dsimp only
  rw [expanded_eq]
  have e := physical_exact z.1.keys w d t j
  exact ⟨e,e.le.trans (primitives_le _ _ _ _ _)⟩

theorem polynomial (p : Profile) {us ws ds js : ℕ → ℕ}
    (hu : Poly us) (hw : Poly ws) (hd : Poly ds) (hj : Poly js) :
    Poly (fun n => ceiling p (us n) (ws n) (ds n) (js n)) ∧
    Poly (fun n => primitives p (us n) (ws n) (ds n) (js n)) := by
  have query := (finite_coins hd (Poly.const (Figure5LimitedEncoding.bits p))).1
  have each := (Poly.const (field p + (2*localRate (portWidth p)+4))).add
    ((Poly.const 2).mul query)
  have rows := (hu.mul each).add (Poly.const 12)
  have repetitions := ((Poly.const 2).mul hj).add (Poly.const 1)
  have work := ((hu.mul (Poly.const (field p))).add hw).add (Poly.const 1)
  have reflect := ((Poly.const 6).mul ((Poly.const (portWidth p)).add work)).add (Poly.const 12)
  have bound : Poly (fun n => ceiling p (us n) (ws n) (ds n) (js n)) :=
    (repetitions.mul rows).add (hj.mul reflect)
  exact ⟨bound,bound.of_le fun _ => primitives_le _ _ _ _ _⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
