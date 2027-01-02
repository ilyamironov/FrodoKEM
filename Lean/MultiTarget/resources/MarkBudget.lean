import MarkCircuit
import MarkAlphabet
import MarkUniform
import MarkPinCount
import MarkProfileSize

/-! Explicit time, width and binary lengths. The number of users varies.
All constants in the Boolean expression estimate are arithmetic
expressions in the profile dimensions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_eval any_size both either eqBit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable (p : Profile) (u : ℕ)

def nodes :=
  u*(askBound p+1) + u*(sameBound p + bodyBound p + u*(sameBound p+2)+4)+1

def gates := 78*(2*nodes p u+1)
def qubits := pinQubits p u (nodes p u)
def bitLength := MarkPrint.capacity p (u*pinCount p) (nodes p u)

theorem raw_bound : bound (test p) u ≤ nodes p u := by
  obtain ⟨ha,hb,hc⟩ := profile_size p
  unfold nodes bound
  change _ ≤ u*(askBound p+1) + u*(sameBound p+bodyBound p+u*(sameBound p+2)+3+1)+1
  gcongr

theorem size_bound : (formula p u).size ≤ nodes p u :=
  (expression_size (test p) u).trans (raw_bound p u)

theorem elementary : ∀ g ∈ emit p u, MarkGate.Elementary g :=
  MarkGate.elementary p (formula p u) (source u) le_rfl

theorem length_bound : Uniform.bitBound p (test p) u ≤ bitLength p u := by
  unfold bitLength Uniform.bitBound MarkPrint.capacity AddressWire.Binary.lineCap
  rw [pin_count]
  have h := raw_bound p u
  gcongr

theorem binary :
    (AddressWire.Binary.encode (emit p u)).length ≤ bitLength p u :=
  (Uniform.bits p (test p) u).trans (length_bound p u)

theorem physical (fee : ℕ) :
    (emit p u).length ≤ gates p u ∧
    AddressWire.charge fee (emit p u) ≤ gates p u ∧
    scratchBits p u ≤ 3*nodes p u+2 ∧
    Storage.bits (AddressWire.Space p (width p u)) ≤ qubits p u := by
  obtain ⟨n,t,_⟩ := MarkGate.cost p (formula p u) (source u) (k:=scratchBits p u) le_rfl fee 0 0
  have sz := size_bound p u
  have h : 78*(2*(formula p u).size+1) ≤ gates p u := by unfold gates; gcongr
  refine ⟨n.trans h,t.trans h,by unfold scratchBits; gcongr,?_⟩
  exact (pin_qubits p u (formula p u).size).trans (by
    unfold qubits pinQubits laneQubits
    gcongr)

theorem no_queries {t : ℕ} (c : Coins p t) :
    (AddressWire.run (emit p u)).calls = 0 ∧
      (AddressWire.compile c (emit p u)).queries = 0 :=
  MarkGate.no_queries (formula p u) (source u) le_rfl c

theorem poly {U : ℕ → ℕ} (hu : Poly U) :
    Poly (fun i => nodes p (U i)) ∧ Poly (fun i => gates p (U i)) ∧
    Poly (fun i => qubits p (U i)) ∧ Poly (fun i => bitLength p (U i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have owner := ((Poly.const (sameBound p + bodyBound p)).add
    (hu.mul (Poly.const (sameBound p+2)))).add (Poly.const 4)
  have size := ((hu.mul (Poly.const (askBound p+1))).add (hu.mul owner)).add one
  have cost := (Poly.const 78).mul ((two.mul size).add one)
  have wd := (hu.mul (Poly.const (pinCount p))).add ((three.mul size).add two)
  have line := three.add (two.mul (((three.mul wd).add three).mul (Poly.const (23+2*portWidth p))))
  exact ⟨size,cost,pinQubits_poly p hu size,cost.mul line⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
