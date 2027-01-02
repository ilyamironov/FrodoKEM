import RoutePacketBits
import RouteTypes

/-! Load a public operand bit from its position in the serialized packet.
The cursor selects a user or defaults to user zero when out of range.
Only a single public bit is read per literal. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet serial)
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (index0 safe)
open PacketBit
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 7500

variable {p : Profile} {u c d : ℕ}

def literalOffset (p : Profile) (u c v : ℕ) : Literal p → ℕ
  | .key i j k => v*(8*p.pkBytes) + keyPos p i j k
  | .matrix i j k => inputSize p u c + v*(p.n*(p.n*p.d)) + matrixPos p i j k
  | .fallback b => u*(8*p.pkBytes) + u*(8*p.secBytes) + fallbackPos p b

theorem literalBit [NeZero u] [NeZero c] (z : Packet p u c) (v : Fin u) (l : Literal p) :
    (serial true z)[literalOffset p u c v.val l]? = some (literal z v l) := by
  cases l with
  | key i j k => exact keyBit z v i j k
  | matrix i j k => exact matrixBit z v i j k
  | fallback b => exact fallbackBit z b

variable {U C : ℕ → ℕ} [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]
  {f : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
  (sz : Sizes U C) (idx : Counter (packetInput p U C true) d f) (l : Literal p)

def literalCounter : Counter (packetInput p U C true) d (fun n z r =>
    literalOffset p (U n) (C n) (index0 (U n) (f n z r)).val l) := by
  let v := safe idx sz.users
  let num : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let col : Counter (packetInput p U C true) d (fun n _ _ => C n*challengeSize p) :=
    (Counter.unary sz.caps (challengeSize p)).congr (fun _ _ _ _ => Nat.mul_comm _ _)
  let keys := num.mul (Counter.const (8*p.pkBytes))
  let bytes := num.mul (Counter.const (8*p.secBytes))
  cases l with
  | key i j k => exact (v.mul (Counter.const (8*p.pkBytes))).add (Counter.const (keyPos p i j k))
  | matrix i j k =>
    let start := keys.add (bytes.add (num.mul col))
    exact (start.add (v.mul (Counter.const (p.n*(p.n*p.d))))).add (Counter.const (matrixPos p i j k))
  | fallback b => exact (keys.add bytes).add (Counter.const (fallbackPos p b))

def literalReader : Read (packetInput p U C true) d (fun n z r =>
    literal z (index0 (U n) (f n z r)) l) :=
  ((packetAt true (literalCounter sz idx l)).map (fun b => b.getD false)).congr
    (fun _ _ _ _ => by rw [literalBit]; rfl)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
