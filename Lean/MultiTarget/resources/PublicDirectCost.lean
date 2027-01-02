import PublicStartup
import PublicDecision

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
set_option maxHeartbeats 130000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Startup, address and decision scripts start with blank work tape.
Combine printer, decoder, physical instructions and active registers. -/
open SynthReader (charge tokens)
open Structural.Control StructPort.Route
namespace Direct
variable {X : ℕ → Type} {input word : ∀ i, X i → List Bool}
    (f : Uniform input word) (i : ℕ) (z : X i)
    {p : Profile} {w : ℕ} (xs : List (Op p (w+1))) (g t : ℕ)

def elapsed := f.time i + charge xs g + blockPhysical t xs

def active (j : ℕ) :=
  (f.machine.run i (input i z) j).space + (tokens xs).length * slot p w g +
    (portWidth p + (w+1))

def peak := Finset.univ.sup fun j : Fin (f.time i + 1) => active f i z xs g j.val

theorem bounded {T S : ℕ} (h : elapsed f i xs g t ≤ T ∧ ∀ j ≤ f.time i, active f i z xs g j ≤ S) :
    elapsed f i xs g t ≤ T ∧ peak f i z xs g ≤ S :=
  ⟨h.1, Finset.sup_le fun j _ => h.2 _ (Nat.le_of_lt_succ j.isLt)⟩

end Direct

variable (x : Input) (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (t : ℕ)
namespace Startup
def spent := Direct.elapsed (printer x) i (Wide.setPort x.p (span x i)) (budget x i) t
def live := Direct.peak (printer x) i z (Wide.setPort x.p (span x i)) (budget x i)
theorem total_charged : spent x i t ≤ time x i ∧ live x i z ≤ space x i :=
  Direct.bounded (printer x) i z (Wide.setPort x.p (span x i)) (budget x i) t (charged x i t z)
end Startup

variable [∀ i, NeZero (x.u i)]
namespace Address
def spent := Direct.elapsed (printer x) i (ops x i z) (budget x i) t
def live := Direct.peak (printer x) i z (ops x i z) (budget x i)
theorem total_charged : spent x i z t ≤ time x i ∧ live x i z ≤ space x i :=
  Direct.bounded (printer x) i z (ops x i z) (budget x i) t (charged x i z t)
end Address

variable [∀ i, NeZero (x.c i)]
namespace Decision
def spent := Direct.elapsed (printer x) i (ops x i z) (budget x i) t
def liveCost := Direct.peak (printer x) i z (ops x i z) (budget x i)
theorem total_charged : spent x i z t ≤ time x i ∧ liveCost x i z ≤ space x i :=
  Direct.bounded (printer x) i z (ops x i z) (budget x i) t (charged x i z t)
end Decision

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
