import DirectPrice
import DirectUniform

/-! The compiler returns a width and the serialized physical stream.
It fails on unsupported opcodes. The independent decoder and pricing
theorems apply to every successful result. -/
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

open Wire
section
variable [NeZero u]

def compile (w u : ℕ) [NeZero u] (g : ℕ) (ops : List (Opcode p)) :
    Option (ℕ × List (Token p)) :=
  (Flow.decode ops (start p w u)).map fun a =>
    (Board.wires p w a.count (g+g),encode p g a)

theorem compiled_cost {ops : List (Opcode p)} {g v : ℕ} {xs : List (Token p)}
    (ok : compile w u g ops = some (v,xs)) (t privatePrice sharedPrice localPrice : ℕ) :
    xs.length ≤ (3*v+6)*(16*ops.length+(g+g)+1) ∧
    ((parse v xs).compile t).program.weighted privatePrice sharedPrice localPrice ≤
      ops.length*sharedPrice + (16*ops.length+20*g+7)*localPrice := by
  obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have le := (Flow.decoded (Classical.arbitrary (Table p)) _ _ _ h).2
  have cc := a.counts
  constructor
  · exact (a.length_bound p g).trans (Nat.mul_le_mul_left _ (by omega))
  · rw [Flow.charged]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (cc.1.trans le)) (Nat.mul_le_mul_right _ (by omega))

variable [LinearOrder (Derive p)] [NeZero c]
  (code : (Fin u → Pub p) → List (Opcode p)) (g : ℕ) (base : Ietf.Primitives)
  (fit : ∀ T pk, Parallel.Fits ((Source.strategy p w u T code).play pk) g g g)
  (words : PublicData p u c → List (Token p)) (v : ℕ)

theorem compiled_refines
    (ok : ∀ z, compile w u g (code z.keys) = some (v,words z)) :
    Refines (fun z => parse v (words z)) base
      (fun T => Source.strategy p w u T code) g g g fit := by
  apply refines
  intro z
  obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp (ok z)
  exact ⟨a,h,(Prod.mk.inj eq).1.symm,(Prod.mk.inj eq).2.symm⟩

end

namespace Series
variable {users caps : ℕ → ℕ} (p : Profile) (s : List Kind)
    (sz : Sizes users caps) (n : ℕ) [NeZero (users n)]

theorem compiled_stream (z : MatrixOracle.Packet p (users n) (caps n)) :
    Direct.compile n (users n) (g s n) ((source p users s).code n z.1.keys) =
      some (last p s n,(schedule p s sz).words n z) := by
  apply Option.map_eq_some_iff.mpr
  refine ⟨cycles n s n,decoded p n (users n) s n,Prod.ext ?_ (compiled p s sz n z).symm⟩
  dsimp only
  rw [cycles_count]

end Series
end
end Frodo.Security.SeedOnly.UniformGate.Direct
