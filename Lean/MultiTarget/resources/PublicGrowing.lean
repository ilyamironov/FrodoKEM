import PublicBitEnvelope
import PublicAccessEnvelope

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Envelope
variable {N r x y : ℕ → ℕ} {F : ℕ → Input}

def indexedTime (f : Input) (i r x y : ℕ) :=
  time f i r x y + Series.Access.time (f.q i) (bound f i)

def indexedSpace (f : Input) (i r : ℕ) :=
  space f i r + Series.Access.space (f.q i) (bound f i)

theorem indexed_poly (h : Stable N F) (hr : Poly r) (hx : Poly x) (hy : Poly y) :
    (Poly fun i => indexedTime (F i) (N i) (r i) (x i) (y i)) ∧
    Poly fun i => indexedSpace (F i) (N i) (r i) := by
  obtain ⟨pt,ps,hb⟩ := polynomial h hr hx hy
  obtain ⟨atime,aspace⟩ := Series.Access.poly h.depth.value hb
  exact ⟨pt.add atime,ps.add aspace⟩

variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "proj" => ofFamily a sz

theorem directory (i : ℕ) (z : Packet p (U i) (C i)) :
    Series.accessSpent a sz i z ≤ Series.Access.time (Q i) (bound proj i) ∧
    Series.accessLive a sz i z ≤ Series.Access.space (Q i) (bound proj i) := by
  rw [exact_bound]
  exact Series.access_charged a sz i z

end Envelope
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
