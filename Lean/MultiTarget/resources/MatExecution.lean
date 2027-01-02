import MatEnd
import MatPrinted

/-! The exact-rotation program after parsing, for both readout modes.
The running register and per-pass costs exclude the tape generator. -/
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
open Wire Games TwoLevel
open GHS25.Selector.Shift (Law)
variable {users work : ℕ → ℕ} (f : Source.Family p users work)
    [LinearOrder (Derive p)] (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

/-- The storage needed by the running monitor, excluding its description,
the printer, and the externally provided oracles. -/
def registerBits :=
  Storage.bits (Port.Addr p × (Fin (users n) → Matrix p) ×
    Assembly.Joint (probes f n)
      (Register p (Pulse.width (board p (work n) (f.uniform.time n)))))

theorem register_poly (hu : Poly users) : Poly (registerBits f) := by
  have b := board_poly f
  have pulse := (b.add (Poly.const 2)).add (b.add (Poly.const 3))
  have flag : Poly (fun i => Nat.clog 2 (2 * probes f i + 2)) :=
    (((Poly.const 2).mul (probes_poly f)).add (Poly.const 2)).of_le
      fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact ((Poly.const (addressBits p)).add ((hu.mul (Poly.const (p.n*(p.n*p.d)))).add
    (flag.add ((Poly.const (portWidth p)).add pulse)))).of_le
      fun i => Circuit.machine_bits p (users i) (slots p) (width p (work i) (f.uniform.time i))
        (probes f i)

def passPrice (v x y : ℕ) :=
  Circuit.privateReads p * v + Circuit.expansionReads p * x +
    (4 * Circuit.listingBound p (slots p) (width p (work n) (f.uniform.time n)) (probes f n)
      + 10 * probes f n + 7) * ((58 * board p (work n) (f.uniform.time n) + 51) * y)

theorem monitor_work (A : Oracle p) (z : PublicData p (users n) cap) (v x y : ℕ) :
    (runMonitor f n cap A z).program.weighted v x y ≤ passPrice f n v x y :=
  Circuit.machine_work (w:=width p (work n) (f.uniform.time n)) (index p)
    (controllers f n cap z ((Port.fill A z.keys).perm (Port.blank p,empty p (users n))).2)
    (probes f n) v x y

/-- The matrix cache is populated once. At a fixed private tape its
lookups and the two reflections per round have local price y. -/
theorem amplified_work (A : Oracle p) (z : PublicData p (users n) cap)
    (h : PrivateCoins.Tape p) (j x y : ℕ) :
    let M := runMonitor f n cap A z
    (Port.fill A z.keys).gates + ((M.program.lower h).amplify M.initial M.hits j).charge x y ≤
      users n * p.n * rowPrice p + ((2*j+1) * passPrice f n y x y + 2*j*y) := by
  intro M
  rw [(Port.fill_cost A z.keys).1,Shared.Circuit.amplify_cost,Program.weighted_lower]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (monitor_work f n cap A z y x y)) _) _

theorem monitor_test (base : Ietf.Primitives) :
    Shared.test (fullMachine (runMonitor f n cap (ofBase p base))) =
      publicTest base (f.strategy n) cap (f.uniform.time n) (f.uniform.time n)
        (f.uniform.time n) (f.fit n) :=
  Shared.test_eq _ _ _ _ _ _ _ (monitor_implements f n cap base)

/-- End-to-end equality, including the physical printer and parser.
Both modes use the same program for every completion of each packet. -/
theorem Printed.test_eq (base : Ietf.Primitives) (k : ℕ) :
    Shared.test (fullMachine (Assembly.emit (Printed.build f n cap k (ofBase p base))
      (probes f n))) = publicTest base (f.strategy n) cap (f.uniform.time n)
        (f.uniform.time n) (f.uniform.time n) (f.fit n) := by
  rw [Printed.build_eq]
  exact monitor_test f n cap base

theorem Printed.source_test (u c w : ℕ) [NeZero u] [NeZero c]
    (src : List (Opcode p)) (base : Ietf.Primitives) (j : ℕ) :
    let a := Physical.Printer.family p (fun _ => u) w src
    Shared.test (fullMachine (Assembly.emit (Printed.build a 0 c j (ofBase p base))
      (probes a j))) = publicTest base (a.strategy j) c (a.uniform.time j)
        (a.uniform.time j) (a.uniform.time j) (a.fit j) := by
  intro a
  exact Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _
    ((Printed.all_opcodes u c w src (fun _ : Unit => base) j ()).parts))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
