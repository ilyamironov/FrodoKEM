import UniformCCA

/-! Execute the two uniform generators on the public input and identify
the resulting source strategy and compiled monitor as functions. Both
execution budgets come from the corresponding unary clock generator. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5Expansion Figure5MeasuredMulti
open Simulation.UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 6500

variable {p : Profile} {users caps work wires : ℕ → ℕ}

/-- Read the value of a unary size, width or clock generator. -/
def unaryValue {f : ℕ → ℕ}
    (g : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (f n) true))
    (n : ℕ) : ℕ :=
  (g.machine.run n [] (g.time n)).output.length

theorem unaryValue_eq {f : ℕ → ℕ}
    (g : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (f n) true))
    (n : ℕ) : unaryValue g n = f n := by
  unfold unaryValue
  rw [(g.generates n ()).2,List.length_replicate]

namespace Source.Family
variable (a : Family p users work)

def fromMachine (n : ℕ) [NeZero (users n)] (T : Table p) :
    Parallel.Strategy p (Aux p (work n)) 1 (users n) :=
  Source.strategy p (work n) (users n) T fun pk =>
    (a.uniform.machine.run n (sourceInput pk) (unaryValue a.boundGen n)).output

theorem generated (n : ℕ) (pk : Fin (users n) → Pub p) :
    a.uniform.machine.emits n (sourceInput pk) (unaryValue a.boundGen n) (a.code n pk) := by
  rw [unaryValue_eq]
  exact a.uniform.generates n pk

theorem fromMachine_eq (n : ℕ) [NeZero (users n)] : a.fromMachine n = a.strategy n := by
  funext T
  exact congrArg (Source.strategy p (work n) (users n) T)
    (funext fun pk => (a.generated n pk).2)

end Source.Family

namespace Schedule
variable (b : Schedule p users caps wires)

def fromMachine (t n : ℕ) (z : Wire.PublicData p (users n) (caps n)) :=
  let out := (b.uniform.machine.run n (publicInput z) (unaryValue b.boundGen n)).output
  (parse (wires n) out).compile t

theorem generated (n : ℕ) (z : Wire.PublicData p (users n) (caps n)) :
    b.uniform.machine.emits n (publicInput z) (unaryValue b.boundGen n) (b.words n z) := by
  rw [unaryValue_eq]
  exact b.uniform.generates n z

theorem fromMachine_eq (t n : ℕ) : b.fromMachine t n = b.code t n := by
  funext z
  unfold fromMachine
  rw [(b.generated n z).2]
  rfl

end Schedule

theorem generated_sizes (s : Sizes users caps) (a : Source.Family p users work)
    (b : Schedule p users caps wires) (n : ℕ) :
    unaryValue s.users n = users n ∧ unaryValue s.caps n = caps n ∧
    unaryValue a.widthGen n = work n ∧ unaryValue b.widthGen n = wires n :=
  ⟨unaryValue_eq _ _,unaryValue_eq _ _,unaryValue_eq _ _,unaryValue_eq _ _⟩

end
end Frodo.Security.SeedOnly.UniformGate
