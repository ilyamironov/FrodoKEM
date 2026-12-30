import PhysEmit
import PhysFinite

/-! # A complete schedule for fixed public sizes and challenge-driven circuits

The control table depends on the profile, source, user count and challenge
capacity. It can be very large. The same machine works for all unary input
sizes, public data and primitive implementations for these fixed parameters. -/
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
variable (u c : ℕ) [NeZero u] [NeZero c] (w : ℕ)
  (src : List (Opcode p)) (hs : Simple src) (room : demand src ≤ c)

def machineSchedule :
    Schedule p (fun _ => u) (fun _ => c) (fun _ => wires p w (src.length+1)) :=
  letI := finite_public p u c
  let print : PublicData p u c → List (Token p) := emit w src hs room
  { words := fun _ => print
    uniform := Printer.byInput publicInput print publicInput_exact publicInput_injective
    widthGen := Printer.fixed (List.replicate (wires p w (src.length+1)) true) _
    boundGen := Printer.byInputBound publicInput print publicInput_exact publicInput_injective }

variable [LinearOrder (Derive p)] {X : Type}

theorem machine_corresponds (base : X → Ietf.Primitives) (n : ℕ) :
    Corresponds (Printer.family p (fun _ => u) w src)
      (machineSchedule u c w src hs room) base n :=
  reply_corresponds_of_words (Printer.family p (fun _ => u) w src)
    (machineSchedule u c w src hs room) base n (fun _ => hs) (emitted w src hs room)

theorem machine_tokens (n : ℕ) (z : PublicData p u c) :
    ((machineSchedule u c w src hs room).words n z).length ≤
      tokenBound p w (addressWidth p) ((src.length+1)+(src.length+1)) 0 src.length :=
  emit_bound w src hs room z

/-- The same schedule handles every hidden setup, even if a challenge reply
controls the next quantum operation. -/
theorem read_challenge (base : X → Ietf.Primitives) (n : ℕ) (j : Fin (replyWidth p)) :
    let src : List (Opcode p) := [.challenge,.load j,.had,.t,.had]
    Corresponds (Printer.family p (fun _ => u) w src)
      (machineSchedule u c w src (by simp [src,simpleOp])
        (by simpa [src,demand] using (NeZero.one_le : 1 ≤ c))) base n :=
  machine_corresponds u c w _ _ _ base n
end
end Frodo.Security.SeedOnly.UniformGate.Physical
