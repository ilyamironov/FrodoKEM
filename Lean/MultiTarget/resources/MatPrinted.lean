import PhysEmit
import MatPulseTape
import MatEnd
import MatPhysicalSize

/-! Specialize the physical monitor to a fixed source size and fixed
capacity. Its tape printer is a single finite machine on serialized
packets. Its finite set of rotations depends on that specialization. -/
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
open Wire TwoLevel
namespace Printed

local instance packetFinite (p : Profile) (u c : ℕ) : Finite (PublicData p u c) :=
  Physical.finite_public p u c

variable {users work : ℕ → ℕ} (f : Source.Family p users work)
    [LinearOrder (Derive p)] (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

def machine :=
  PulseTape.printer (program f n cap) (serial true) (serial_exact true) serial_injective

def tokenBound := Circuit.listingBound p (slots p) (width p (work n) (f.uniform.time n))
    (probes f n) + 2 * probes f n + 2

theorem length_le (z : Packet p (users n) cap) :
    (PulseTape.tape (program f n cap) z).length ≤ tokenBound f n := by
  rw [PulseTape.tape_size]
  exact Nat.add_le_add (Nat.add_le_add
    (Circuit.listing_size (w:=width p (work n) (f.uniform.time n)) (index p)
      (controllers f n cap z.1 z.2)) le_rfl) le_rfl

/-- Transition count for the specialized printer. The transition table
contains all possible outputs, so its description cost is separate. -/
theorem clock_le (k : ℕ) :
    (machine f n cap).time k ≤ k + (inputSize p (users n) cap +
      users n*(p.n*(p.n*p.d)) + tokenBound f n + 3) := by
  have h : Physical.Printer.greatest (PulseTape.tape (program f n cap)) ≤ tokenBound f n := by
    let := Fintype.ofFinite (Packet p (users n) cap)
    exact Finset.sup_le fun z _ => length_le f n cap z
  change k + (inputSize p (users n) cap + users n*(p.n*(p.n*p.d)) +
    Physical.Printer.greatest (PulseTape.tape (program f n cap)) + 3) ≤ _
  omega

def run (k : ℕ) (A : Oracle p) (z : PublicData p (users n) cap) :=
  let M := machine f n cap
  let rows := ((Port.fill A z.keys).perm (Port.blank p,empty p (users n))).2
  M.machine.run k (serial true (z,rows)) (M.time k)

theorem run_correct (k : ℕ) (A : Oracle p) (z : PublicData p (users n) cap) :
    (run f n cap k A z).state = none ∧
    PulseTape.parse (program f n cap) (run f n cap k A z).output =
      some (monitor f n cap A z) := by
  exact PulseTape.correct (program f n cap) (serial true) (serial_exact true) serial_injective k
    (z,((Port.fill A z.keys).perm (Port.blank p,empty p (users n))).2)

def build (k : ℕ) (A : Oracle p) (z : PublicData p (users n) cap) :=
  (PulseTape.parse (program f n cap) (run f n cap k A z).output).get
    (by rw [(run_correct f n cap k A z).2]; rfl)

theorem build_eq (k : ℕ) (A : Oracle p) :
    build f n cap k A = monitor f n cap A := by
  funext z
  simp only [build, (run_correct f n cap k A z).2, Option.get_some]

theorem corresponds {X : Type} (base : X → Ietf.Primitives) (k : ℕ) :
    Monitor.Corresponds f base n (build f n cap k) := by
  intro x
  rw [build_eq]
  exact monitor_refines f n cap (base x)

/-- One transition table, one alphabet and one register layout for all
public inputs and all sizes of a constant source family. No restriction
on source opcodes, accepted paths, or challenge demand. -/
theorem all_opcodes {X : Type} (u c w : ℕ) [NeZero u] [NeZero c]
    (src : List (Opcode p)) (base : X → Ietf.Primitives) (j : ℕ) :
    Monitor.Corresponds (Physical.Printer.family p (fun _ => u) w src) base j
      (build (Physical.Printer.family p (fun _ => u) w src) 0 c j) :=
  corresponds (Physical.Printer.family p (fun _ => u) w src) 0 c base j

end Printed
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
