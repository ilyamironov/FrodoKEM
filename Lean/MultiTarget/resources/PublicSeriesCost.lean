import PublicSeriesBits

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
set_option maxHeartbeats 260000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Series
open SynthReader (bits)
open SynthReader.Selector (forward Phase pass)
open Stack (bindReg under)
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz

/-! Combined bound for the sequential generator and the public indexed
readers. Include an extra copy of the complete binary output and allow all
indexed workspaces to coexist. The separate readers are charged even if
the sequential output already supplies their images. -/
variable (D : ℕ → ℕ)
def totalTime (i : ℕ) :=
  (printer a sz).time i + bitBound a sz i + Startup.time X i +
    Selector.totalTime a sz i + Detector.totalTime a sz D i

def totalSpace (i : ℕ) :=
  (printer a sz).space i (Loader.input X i) + bitBound a sz i + Startup.space X i +
    Selector.totalSpace a sz i + Detector.totalSpace a sz D i

variable (i : ℕ) (z : Packet p (U i) (C i))

def peak :=
  let m := printer a sz
  Finset.univ.sup fun j : Fin (m.time i+1) =>
    (m.machine.run i (MatrixOracle.serial true z) j.val).space

def spent :=
  (printer a sz).time i + (words a sz i z).length + Startup.spent X i (D i) +
    Selector.spent a sz i z (D i) + Detector.spent a sz D i z

def live :=
  peak a sz i z + (words a sz i z).length + Startup.live X i z +
    Selector.live a sz i z + Detector.live a sz D i z

theorem charged : spent a sz D i z ≤ totalTime a sz D i ∧ live a sz D i z ≤ totalSpace a sz D i := by
  have h : peak a sz i z ≤ (printer a sz).space i (Loader.input X i) :=
    Finset.sup_le fun j _ => (from_packet a sz i z).2 j.val (Nat.le_of_lt_succ j.isLt)
  have b := words_le a sz i z
  obtain ⟨st,ss⟩ := Startup.total_charged X i z (D i)
  obtain ⟨pt,ps⟩ := Selector.charged a sz i z (D i)
  obtain ⟨dt,ds⟩ := Detector.charged a sz D i z
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left b _) st) pt) dt,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h b) ss) ps) ds⟩

theorem total_poly {D : ℕ → ℕ} (hD : Poly D) :
    Poly (totalTime a sz D) ∧ Poly (totalSpace a sz D) := by
  obtain ⟨ft,fs⟩ := polynomial a sz
  have b := bits_poly a sz
  obtain ⟨st,ss,_⟩ := Startup.polynomial (fixed_input X)
  obtain ⟨pt,ps⟩ := Selector.total_poly a sz
  obtain ⟨dt,ds⟩ := Detector.total_poly a sz hD
  exact ⟨(((ft.add b).add st).add pt).add dt,(((fs.add b).add ss).add ps).add ds⟩

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
