import MarkPins
import AddressWireGates

/-! Physical widths of the marker. Each occurrence in the input layout
is counted, even if two pins read the same underlying bit. The lane
includes the two address buses, header, scratch bank and output bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- One flag, two tags, two digests, four matrices, message chunks and
the full collection of 16-bit sample words. -/
def pinCount (p : Profile) :=
  1 + 2*(2+8*p.secBytes+8*p.saltBytes) + 16*p.secBytes +
    (p.n+8)^2*p.d + 64*p.b + 16*(16*p.n+64)

theorem pin_count (p : Profile) : Fintype.card (Pin p) = pinCount p := by
  simp only [← Fintype.card_congr (Pin.proxyTypeEquiv p),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Fintype.card_unit]
  unfold RowCheck.tagWidth pinCount
  ring

def laneQubits (p : Profile) (n k : ℕ) :=
  portWidth p + (AddressWire.extra p + (n+k+1))

theorem lane_qubits (p : Profile) (n k : ℕ) :
    Storage.bits (AddressWire.Space p (n+k+1)) ≤ laneQubits p n k :=
  AddressWire.space_bound p _

def pinQubits (p : Profile) (u s : ℕ) :=
  laneQubits p (u*pinCount p) (3*s+2)

theorem pin_qubits (p : Profile) (u s : ℕ) :
    Storage.bits (AddressWire.Space p (u*Fintype.card (Pin p)+(3*s+2)+1)) ≤
      pinQubits p u s := by
  rw [pin_count]
  exact lane_qubits p _ _

theorem pinQubits_poly (p : Profile) {U S : ℕ → ℕ} (hu : Poly U) (hs : Poly S) :
    Poly fun i => pinQubits p (U i) (S i) :=
  (Poly.const (portWidth p)).add ((Poly.const (AddressWire.extra p)).add
    (((hu.mul (Poly.const (pinCount p))).add (((Poly.const 3).mul hs).add
      (Poly.const 2))).add (Poly.const 1)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
