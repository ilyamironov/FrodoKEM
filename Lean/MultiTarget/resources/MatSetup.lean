import MatEnd
import MatRowLaw

/-! Run the physical monitor directly on the sampled matrix rows.
The opaque primitives are used by the reference semantics only. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open Source PrivateCoins Assembly RewindAmplify QuantumChallengeCell
open Wire SeededEncryption Figure5FreshGenSource
variable {users work : ℕ → ℕ} (f : Source.Family p users work)
    [LinearOrder (Derive p)] (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]
    (base : Ietf.Primitives)

theorem random_setup (G : Figure5FreshMatrixOracle.Table p) :
    Shared.Implements (fullMachine (runMonitor f n cap (reindex p G))) (family p base G)
      (f.strategy n) (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) := by
  rw [← family_table p base G]
  exact monitor_implements f n cap _

theorem shake_setup (method : p.generator = .shake) (t : SHAKEMatrix.RawOracle p) :
    Shared.Implements (fullMachine (runMonitor f n cap (reindex p (SHAKEMatrix.expanded p t))))
      (Figure5FreshGenPrimitives.rawBase p base t) (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) := by
  rw [← raw_shake p method base t]
  exact monitor_implements f n cap _

theorem aes_setup (method : p.generator = .aes) (σ : Figure5FreshAESOracle.Cipher) :
    Shared.Implements
      (fullMachine (runMonitor f n cap (reindex p (Figure5FreshAESOracle.decoded p σ))))
      (Figure5FreshGenAES.rawBase base σ) (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) := by
  rw [← raw_aes p method base σ]
  exact monitor_implements f n cap _
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
