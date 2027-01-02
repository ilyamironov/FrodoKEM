import DirectListing
import DirectPrinterDemo
import MatScheduleGame

/-! An infinite family with an unbounded number of recorded outcomes.
One source printer and one schedule generator work for every size.
Time and memory include the matrix-oracle execution charges. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

namespace Series
variable {users caps : ℕ → ℕ} {X : Type}
  (p : Profile) (s : List Kind) (sz : Sizes users caps)
  (base : X → Ietf.Primitives) [LinearOrder (Derive p)]

omit [LinearOrder (Derive p)] in
theorem compiled (n : ℕ) (z : MatrixOracle.Packet p (users n) (caps n)) :
    (schedule p s sz).words n z = encode p (g s n) (cycles n s n) :=
  (emitted p s sz n z).trans (encode_eq p s n).symm

theorem corresponds (n : ℕ) [NeZero (users n)] [NeZero (caps n)] :
    MatrixOracle.Corresponds (source p users s) (schedule p s sz) base n := by
  apply Direct.corresponds
  intro z
  refine ⟨cycles n s n,decoded p n (users n) s n,?_,compiled p s sz n z⟩
  rw [cycles_count]
  rfl

theorem preservation [∀ n, NeZero (users n)] [∀ n, NeZero (caps n)] :
    (∀ n, MatrixOracle.Corresponds (source p users s) (schedule p s sz) base n) ∧
    (Poly (MatrixOracle.time sz (source p users s) (schedule p s sz) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz (source p users s) (schedule p s sz) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz (source p users s) (schedule p s sz) (amplify (source p users s))) ∧
     Poly (MatrixOracle.space sz (source p users s) (schedule p s sz) (amplify (source p users s)))) :=
  ⟨fun n => corresponds p s sz base n,
    MatrixOracle.bounds sz (source p users s) _ (fun _ => 0) (Poly.const 1),
    MatrixOracle.bounds sz (source p users s) _ (amplify _) (window_poly (probes_poly _))⟩

open MatrixOracle Wire

theorem both (n : ℕ) [NeZero (users n)] [NeZero (caps n)] (x : X)
    (T : Table p) (z : Shared.Input p (users n) (caps n)) (mode : Public.Mode) :
    setupTest (source p users s) caps n (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
    (fullMachine ((schedule p s sz).fromMachine (probes (source p users s) n) n
      (ofBase p (base x))) z).output T mode := by
  rw [MatrixOracle.Schedule.fromMachine_eq]
  exact MatrixOracle.Corresponds.at_input (source p users s) _ (fun _ : Unit => base x) n
    (corresponds p s sz (fun _ : Unit => base x) n) () T z mode

end Series
end
end Frodo.Security.SeedOnly.UniformGate.Direct
