import PhysReplies
import PhysSuccess

/-! A total stream constructor for sources with a syntactic challenge budget.
The budget is sufficient for any distribution of requests among users. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open Wire SparseDB QuantumSparseStorage.SlotGates
variable [NeZero u] [NeZero c]

theorem present (w : ℕ) (src : List (Opcode p)) (hs : Simple src)
    (room : demand src ≤ c) (z : PublicData p u c) :
    (publicStream w (src.length+1) src z).isSome := by
  obtain ⟨ys,i,h⟩ := replies_success_empty (response z) src w hs room
  simp only [publicStream,h,Option.map_some,Option.isSome_some]

def emit (w : ℕ) (src : List (Opcode p)) (hs : Simple src)
    (room : demand src ≤ c) (z : PublicData p u c) :=
  (publicStream w (src.length+1) src z).get (present w src hs room z)

theorem emitted (w : ℕ) (src : List (Opcode p)) (hs : Simple src)
    (room : demand src ≤ c) (z : PublicData p u c) :
    publicStream w (src.length+1) src z = some (emit w src hs room z) :=
  (Option.some_get _).symm

theorem emit_bound [LinearOrder (Derive p)] (w : ℕ) (src : List (Opcode p)) (hs : Simple src)
    (room : demand src ≤ c) (z : PublicData p u c) :
    (emit w src hs room z).length ≤
      tokenBound p w (addressWidth p) ((src.length+1)+(src.length+1)) 0 src.length :=
  stream_bound _ _ _ _ _ (emitted w src hs room z)

theorem finite_public (p : Profile) (u c : ℕ) : Finite (PublicData p u c) := by
  let e : PublicData p u c → Fin (inputSize p u c) → Bool :=
    fun z j => (publicInput z)[j.val]'(by rw [publicInput_exact]; exact j.isLt)
  apply Finite.of_injective e
  intro a b eq
  apply publicInput_injective
  apply List.ext_getElem (by rw [publicInput_exact,publicInput_exact])
  intro i hi _
  exact congrFun eq ⟨i, by rwa [publicInput_exact] at hi⟩
end
end Frodo.Security.SeedOnly.UniformGate.Physical
