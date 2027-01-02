import MonitorAgreement
import CoherentPublic
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 170000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (b : Engine a sz)
    (j : ℕ) (h : Tape p) (T : Table p)
local notation "cap" => caps j
local notation "Q" => a.uniform.time j
local notation "U" => users j
open Coherent (publicView auxiliary)
variable (base : Ietf.Primitives) (v : Wire.PublicData p (users j) (caps j)) (mode : Public.Mode)

theorem source_equation (ok : Correct a sz b j) :
    Shared.test (fullMachine (Assembly.emit (build a sz b j (ofBase p base)) (Q+Q))) =
    publicTest base (a.strategy j) cap Q Q Q (a.fit j) :=
  Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _
    (corresponds a sz b j (fun _ : Unit => base) ok ()).parts)

theorem ideal_output (ok : Correct a sz b j) :
    (ideal a sz b j (v,MatrixOracle.registered (ofBase p base) v.keys) h).output T mode =
    publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (fun i => (v.keys i.1,T,(splitTape p h).1,v.fallback i.1))
      v.salt ((splitTape p h).2.1,(splitTape p h).2.2,v.pads) v.body v.candidate mode := by
  rw [← source_equation a sz b j base ok]
  unfold Shared.test Shared.select Wire.fullMachine
  dsimp only
  rw [show (splitTape p).symm ((splitTape p h).1,(splitTape p h).2.1,(splitTape p h).2.2) = h
    from (splitTape p).symm_apply_apply h]
  dsimp only [ideal,parsed,Assembly.emit,build]

variable {t : ℕ} (coin : Coins p t)
theorem seeded_output (k : ExecutesBody a sz b) :
    (actual a sz b j (v,MatrixOracle.registered (ofBase p base) v.keys) coin).output T mode =
    publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (publicView coin T v) v.salt (auxiliary coin v) v.body v.candidate mode := by
  rw [output_congr (k.agrees a sz b j (v,MatrixOracle.registered (ofBase p base) v.keys) T base coin) mode]
  unfold publicView auxiliary
  exact ideal_output a sz b j (PrivateCoins.eval coin) T base v mode (k.correct a sz b j)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
