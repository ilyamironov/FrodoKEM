import RouteLowerEvent
import MatLength
import RouteExampleSource

/-! The generated readout enumerates an exponentially large set even
when the source emits no instructions. This is a lower bound for this
specific compilation strategy. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open private MatrixOracle.Printed.not_poly_two from MatLength
variable {p : Profile} [LinearOrder (Derive p)] {w n q d k u c : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)

attribute [local irreducible] compile check launch baseLayout

/-- At least one token for each choice of the `work n` untouched bits.
The estimate holds for every public packet that selects empty code. -/
theorem stream_min (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users n) cap) (nil : a.code n z.1.keys = []) :
    2^(work n) ≤ (stream a n cap z).length := by
  apply le_trans _ (Lower.tail_min (Routed.listing (pieces a n cap z) (depth a n) (probes a n)))
  exact Lower.read_min (programs a n cap z) (Lower.nil_run a n cap z nil)
    z.1.candidate (compile a n cap).room

theorem stream_not_poly [∀ i, NeZero (users i)] (caps : ℕ → ℕ) [∀ i, NeZero (caps i)]
    (z : ∀ i, Packet p (users i) (caps i)) (nil : ∀ i, a.code i (z i).1.keys = [])
    (growth : ∀ i, i ≤ work i) :
    ¬ Poly (fun i => (stream a i (caps i) (z i)).length) := by
  intro h
  apply MatrixOracle.Printed.not_poly_two
  exact h.of_le fun i => (Nat.pow_le_pow_right (by decide : 0 < 2) (growth i)).trans
    (stream_min a i (caps i) (z i) (nil i))

namespace Lower

/-- One source machine halts immediately and a second machine copies the
unary input length to specify the number of spectator bits. -/
abbrev emptyFamily (p : Profile) := Routed.Example.empty p (fun _ => 1)

theorem source_time (p : Profile) (n : ℕ) : (emptyFamily p).uniform.time n = 1 := rfl

theorem exponential (n : ℕ) (z : Packet p 1 1) :
    2^n ≤ (stream (emptyFamily p) n 1 z).length :=
  stream_min (emptyFamily p) n 1 z rfl

theorem not_polynomial (z : Packet p 1 1) :
    ¬ Poly (fun n => (stream (emptyFamily p) n 1 z).length) :=
  stream_not_poly (emptyFamily p) (fun _ => 1) (fun _ => z)
    (fun _ => rfl) (fun _ => le_rfl)

def packet (p : Profile) : Packet p 1 1 :=
  (⟨(fun _ => ⟨Classical.arbitrary (Ietf.Bytes 16),Classical.arbitrary _⟩),Classical.arbitrary _,Classical.arbitrary _,
     Classical.arbitrary _,(fun _ => ⟨Classical.arbitrary _,Classical.arbitrary _⟩),Classical.arbitrary _⟩,Classical.arbitrary _)

theorem no_printer (p : Profile) [LinearOrder (Derive p)] :
    ¬ Nonempty (Routed.Printer (emptyFamily p) (blocksFor (emptyFamily p) (fun _ => 1))) := by
  rintro ⟨g⟩
  exact not_polynomial (packet p) (g.print.output_poly (fun _ => packet p))

end Lower
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
