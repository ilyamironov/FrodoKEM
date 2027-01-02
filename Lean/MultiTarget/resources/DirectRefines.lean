import DirectColumns
import MatSchedule

/-! Transfer a public token generator to the original matrix-oracle obligation. -/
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

open Physical RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
open Games QuantumDecapInstrument.Sequence Wire
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open SparseDB

section
variable [NeZero u] [NeZero c] (code : (Fin u → Pub p) → List (Opcode p))
  (g : ℕ) (base : Ietf.Primitives)
  (fit : ∀ T pk, Parallel.Fits ((Source.strategy p w u T code).play pk) g g g)
  (words : PublicData p u c → List (Token p)) (v : ℕ)

theorem refines
    (ok : ∀ z, ∃ a : Flow w, Flow.decode (code z.keys) (start p w u) = some a ∧
      v = Board.wires p w a.count (g+g) ∧ words z = encode p g a) :
    Refines (fun z => parse v (words z)) base
      (fun T => Source.strategy p w u T code) g g g fit := by
  intro setup s aux body m
  let pubs := fun i => (setup (i,0)).1
  let T := (setup (0,0)).2.1
  let dg := (setup (0,0)).2.2.1
  let z : PublicData p u c := ⟨pubs,fun i => (setup (i,0)).2.2.2,s,aux.2.2,body,m⟩
  obtain ⟨a,dec,width,emit⟩ := ok z
  have play : (Source.strategy p w u T code).play pubs = a.program T :=
    (Flow.decoded T _ _ _ dec).1
  subst v
  dsimp only
  rewrite [emit]
  exact flow_columns T a dg Hist.empty _ _ _ _ _ play _ _ _ s aux body _ m
end

variable {users caps work widths : ℕ → ℕ} {X : Type}
  (a : Source.Family p users work) (b : MatrixOracle.Schedule p users caps widths)
  (base : X → Ietf.Primitives) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]

theorem corresponds
    (ok : ∀ z : MatrixOracle.Packet p (users n) (caps n),
      ∃ t : Flow (work n), Flow.decode (a.code n z.1.keys) (start p (work n) (users n)) = some t ∧
      widths n = Board.wires p (work n) t.count (a.uniform.time n + a.uniform.time n) ∧
      b.words n z = encode p (a.uniform.time n) t) :
    MatrixOracle.Corresponds a b base n := by
  intro x
  apply refines _ _ _ _ (fun z => b.words n (b.prepare n (MatrixOracle.ofBase p (base x)) z))
  intro z
  exact ok (b.prepare n (MatrixOracle.ofBase p (base x)) z)

end
end Frodo.Security.SeedOnly.UniformGate.Direct
