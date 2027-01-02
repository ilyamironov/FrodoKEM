import PublicDiagonalRows
import PublicDirectoryRead
import FreeCosted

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
open DiagonalRows (pair detector)
def bound (x : Input) (i : ℕ) :=
  let q := x.q i
  Startup.budget x i + SynthReader.Selector.count q * (DiagonalRows.pair x i).output +
    SynthReader.Detector.count q * (detector x i 0).output

variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz

theorem exact_bound (i : ℕ) :
    bound X i = Series.bitBound a sz i := by
  change Startup.budget X i + SynthReader.Selector.count (Q i) *
    (Series.pairBudget (C:=C) a i + 0) +
    SynthReader.Detector.count (Q i) * (Series.testBudget a sz i + 0) = _
  simp only [Nat.add_zero,Series.bitBound]

theorem generated (i : ℕ) (z : Packet p (U i) (C i)) :
    (Series.packets a sz i (MatrixOracle.serial true z)).length ≤ bound X i := by
  rw [Series.packets_eq,exact_bound]
  have e := Series.words_le a sz i z
  rw [Series.words_eq] at e
  exact e

section
variable {N r x y : ℕ → ℕ} {F : ℕ → Input}
theorem bound_poly (h : Stable N F) : Poly fun i => bound (F i) (N i) := by
  have q := h.depth.value
  have c : Poly (fun i => SynthReader.Selector.count ((F i).q (N i))) :=
    ((Poly.const 1).add ((q.add q).add (q.add q))).mul ((Poly.const 4).mul q)
  obtain ⟨a,b⟩ := DiagonalRows.physical_poly h (Poly.const 0)
  exact (((Startup.polynomial h).2.2).add (c.mul a.output)).add
    (((q.add q).add (Poly.const 1)).mul b.output)

def time (f : Input) (i r x y : ℕ) :=
  let depth := Free.Primitive.depth (f.u i) (f.q i) r
  Startup.time f i + 9*bound f i + DiagonalRows.time f i depth +
    Free.Primitive.charge f.p (f.w i) (f.u i) (f.c i) (f.q i) r x y

def space (f : Input) (i r : ℕ) :=
  let depth := Free.Primitive.depth (f.u i) (f.q i) r
  Startup.space f i + 2*bound f i + DiagonalRows.space f i depth +
    Free.Primitive.space f.p (f.w i) (f.u i) (f.c i) (f.q i) r

/-- Vary the profile and all public widths together. These expressions
charge row decoding, the row blocks and the mixed execution model.
The time to generate the packet-dependent bits is separate. -/
theorem polynomial (h : Stable N F) (hr : Poly r) (hx : Poly x) (hy : Poly y) :
    (Poly fun i => time (F i) (N i) (r i) (x i) (y i)) ∧
    (Poly fun i => space (F i) (N i) (r i)) ∧
    Poly fun i => bound (F i) (N i) := by
  obtain ⟨st,ss,_⟩ := Startup.polynomial h
  have ht := Free.Primitive.depth_poly h.users.value h.depth.value hr
  obtain ⟨dt,ds,_⟩ := DiagonalRows.polynomial h ht
  obtain ⟨pt,ps,_⟩ := Free.Primitive.polynomial (P:=fun i => (F i).p) h.work.value
    h.users.value h.caps.value h.depth.value hr hx hy h.n h.d h.seed h.out h.salt
  have b := bound_poly h
  exact ⟨((st.add ((Poly.const 9).mul b)).add dt).add pt,
    ((ss.add ((Poly.const 2).mul b)).add ds).add ps,b⟩
end
end Envelope
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
