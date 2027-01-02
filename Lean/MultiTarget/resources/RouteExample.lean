import RouteExampleTemplate

/-! A uniform growing-width family. Repetition of a flip, Hadamard, T,
inverse T or a tagged expansion is decoded by the physical compiler.
The printer emits that exact listing with the prescribed probe count
for every size and every registered input. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Example
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u c : ℕ → ℕ} {X : Type}

/-- Either example supplies all the data, including unary source and
target clocks. The code equation can also instantiate other repetition
counts. -/
structure Series (p : Profile) (u : ℕ → ℕ) where
  source : Source.Family p u (fun n => n)
  kind : Kind
  count : ℕ → ℕ
  loops : Repeater count
  ticks : Repeater source.uniform.time
  code : ∀ n pk, source.code n pk = List.replicate (count n) (kind.op p)

def idle (p : Profile) (u : ℕ → ℕ) : Series p u :=
  ⟨empty p u,.flip,fun _ => 0,.const 0,.const 1,fun _ _ => rfl⟩

def active (p : Profile) (u : ℕ → ℕ) (b : Kind) : Series p u :=
  ⟨repeated (b.op p) u,b,fun n => n,.size,clock,fun _ _ => rfl⟩

namespace Series
variable (s : Series p u) (sz : Sizes u c)

def schedule : MatrixOracle.Schedule p u c (width p s.source.uniform.time) :=
  let t := template p s.kind s.loops s.ticks
  Routed.schedule s.source (t.blocks u c) (t.printer s.source sz (widths p s.ticks) s.ticks)

theorem emitted (n : ℕ) (z : MatrixOracle.Packet p (u n) (c n)) :
    Physical.compile n (s.source.uniform.time n) (s.source.code n z.1.keys) =
      some ((s.schedule sz).words n z) := by
  rw [s.code]
  exact compiled p s.kind s.loops s.ticks n (depth s.source n) (MatrixOracle.serial true z)

variable (base : X → Ietf.Primitives) [LinearOrder (Derive p)]
theorem corresponds (n : ℕ) [NeZero (u n)] [NeZero (c n)] :
    MatrixOracle.Corresponds s.source (s.schedule sz) base n := by
  intro x
  let A := MatrixOracle.ofBase p (base x)
  let stream := fun z => (s.schedule sz).words n ((s.schedule sz).prepare n A z)
  exact Physical.compiled_refines (s.source.code n) (s.source.uniform.time n)
    (base x) (s.source.fit n) stream
    (fun z => s.emitted sz n ((s.schedule sz).prepare n A z))

theorem preservation [∀ n, NeZero (u n)] [∀ n, NeZero (c n)] :
    (∀ n, MatrixOracle.Corresponds s.source (s.schedule sz) base n) ∧
    (Poly (MatrixOracle.time sz s.source (s.schedule sz) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz s.source (s.schedule sz) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz s.source (s.schedule sz) (amplify s.source)) ∧
     Poly (MatrixOracle.space sz s.source (s.schedule sz) (amplify s.source))) :=
  ⟨fun n => s.corresponds sz base n,
    MatrixOracle.bounds sz s.source _ (fun _ => 0) (Poly.const 1),
    MatrixOracle.bounds sz s.source _ (amplify s.source) (window_poly (probes_poly s.source))⟩
end Series

variable (p : Profile) (sz : Sizes u c) (base : X → Ietf.Primitives) [LinearOrder (Derive p)]
    (n : ℕ) [NeZero (u n)] [NeZero (c n)]

theorem empty_corresponds :
    MatrixOracle.Corresponds (empty p u) ((idle p u).schedule sz) base n :=
  (idle p u).corresponds sz base n

theorem repeated_corresponds (b : Kind) :
    MatrixOracle.Corresponds (repeated (b.op p) u) ((active p u b).schedule sz) base n :=
  (active p u b).corresponds sz base n

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Example
