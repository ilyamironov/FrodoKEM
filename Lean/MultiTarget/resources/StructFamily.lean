import StructClock
import StructColumns
import StructPrice
import MatScheduleGame

/-! Link the public emitter to the original matrix-aware schedule.
The assumptions name the individual instruction checks and a finite
description machine. Neither the emitted script nor the game output
is assumed to be correct. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open MatrixOracle (Packet)
variable {users caps work wires : ℕ → ℕ} (a : Source.Family p users work)

def depth (n : ℕ) := 4*a.uniform.time n

theorem depth_poly : Poly (depth a) := (Poly.const 4).mul a.uniform.polynomial

abbrev Blocks (p : Profile) (u c v : ℕ → ℕ) :=
  ∀ n, Packet p (u n) (c n) → Pieces p (v n)

variable (b : Blocks p users caps wires)

def words (n : ℕ) (z : Packet p (users n) (caps n)) :=
  emit (b n z) (depth a n) (probes a n)

theorem count (n : ℕ) (z : Packet p (users n) (caps n)) :
    (parse (wires n) (words a b n z)).cells.length = probes a n :=
  probe_count _ _ _

/-- Obligations for a *uniform* family of descriptions. A polynomial
bound on the number of words alone does not give such a machine. -/
structure Printer where
  print : Uniform (fun _ => MatrixOracle.serial true) (words a b)
  width : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (wires n) true)
  time : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (print.time n) true)

def schedule (g : Printer a b) : MatrixOracle.Schedule p users caps wires :=
  ⟨true, words a b, g.print, g.width, g.time⟩

section
variable {X : Type} (base : X → Ietf.Primitives) (n : ℕ)
    [LinearOrder (Derive p)] [NeZero (users n)] [NeZero (caps n)]
local notation "J" => GHS5.Slot (users n) (caps n)

/-- Local checks for each completion of the public packet. The pieces
cannot read the completions except through finite oracle instructions. -/
def Checked : Prop :=
  ∀ (x : X) (v : J → Rich p) (s : J → Salt p) (aux : Shared.Coins p (users n) (caps n))
      (body : J → Body p) (m : J → Field p),
    let pubs : Fin (users n) → Pub p := fun i => (v (i,0)).1
    let T := (v (0,0)).2.1
    let g := (v (0,0)).2.2.1
    let fb := fun i => (v (i,0)).2.2.2
    let dig := g ∘ pubs
    let enc := fun y => (pke p (primitives p (base x) T)).encrypt (pubs (digestOwner p dig y))
    let t := (a.strategy n T).play pubs
    let z : PublicData p (users n) (caps n) := ⟨pubs,fb,s,aux.2.2,body,m⟩
    Lowered dig fb enc TwoMarks.pad (Wire.emit g (Parallel.compile t) Hist.empty)
      ((a.strategy n T).initial pubs) s aux body ((splitTape p).symm (g,aux.1,aux.2.1)) T m
      (b n (z,MatrixOracle.registered (MatrixOracle.ofBase p (base x)) pubs))
      (a.uniform.time n) (depth a n)

theorem corresponds (g : Printer a b) (ok : Checked a b base n) :
    MatrixOracle.Corresponds a (schedule a b g) base n := by
  intro x v s aux body m
  dsimp only
  rw [MatrixOracle.Schedule.build_eq]
  exact columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Source.Adaptive.timed_generated a n (caps n) _ _ _) (ok x v s aux body m)
end

/-- End-to-end conditional on a printer and the local checks. Times and
spaces include the machine, the matrix port and the private evaluator. -/
theorem preservation {X : Type} (base : X → Ietf.Primitives)
    [LinearOrder (Derive p)] [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
    (sz : Sizes users caps) (g : Printer a b) (ok : ∀ n, Checked a b base n) :
    (∀ n, MatrixOracle.Corresponds a (schedule a b g) base n) ∧
    (Poly (MatrixOracle.time sz a (schedule a b g) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (schedule a b g) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (schedule a b g) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (schedule a b g) (amplify a))) :=
  ⟨fun i => corresponds a b base i g (ok i),
    MatrixOracle.bounds sz a _ (fun _ => 0) (Poly.const 1),
    MatrixOracle.bounds sz a _ (amplify a) (window_poly (probes_poly a))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed
