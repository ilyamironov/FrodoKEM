import AddressFrame

/-! Exact per-instruction sizes and schedule bounds in output bits.
The longest legacy instructions can move three wires across the full
register. Address-bus instructions pay only for the two unary indices.
Framing overhead is charged even when all blocks are empty. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}

/-- Legacy opcode, unary payload size, and the full encoded payload. -/
def lineCap (p : Profile) (w : ℕ) := 3 + 2*((3*w+3)*(23+2*portWidth p))

theorem old_length (g : Op p (w+1)) :
    (old g).length = (Assembler.instruction g).length * (23+2*portWidth p) :=
  MatrixOracle.Demand.Binary.encoded_size _

theorem legacy_length (g : Op p (w+1)) :
    (line (.legacy g)).length =
      3 + 2*((Assembler.instruction g).length * (23+2*portWidth p)) := by
  simp only [line,natBits,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,old_length]
  omega

theorem pin_le (j : Pin p) : (pinBits j).length ≤ portWidth p + 1 := by
  cases j <;> simp only [portWidth,pinBits,natBits,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil] <;> omega

theorem line_lb (g : Instr p (w+1)) : 2 ≤ (line g).length := by
  cases g <;> simp only [line,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem line_le (g : Instr p (w+1)) : (line g).length ≤ lineCap p w := by
  have hc : portWidth p + w + 5 ≤ lineCap p w := by
    unfold lineCap
    rw [Nat.add_mul,Nat.mul_add (3*w) 23,Nat.mul_add 3 23]
    omega
  cases g with
  | queryT | queryH => simp only [line,List.length_cons,List.length_nil]; omega
  | legacy g =>
    rw [legacy_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ (Assembler.instruction_le g))) 3
  | read j i | write i j =>
    have h := pin_le j
    simp only [line,natBits,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate]
    omega

theorem encode_lb (xs : List (Instr p (w+1))) : 2*xs.length ≤ (encode xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [show encode (g::gs) = line g ++ encode gs from List.flatMap_cons,
      List.length_append,List.length_cons]
    have h := line_lb g
    omega

theorem encode_le (xs : List (Instr p (w+1))) :
    (encode xs).length ≤ xs.length * lineCap p w := by
  induction xs with
  | nil => simp [encode]
  | cons g gs ih =>
    rw [show encode (g::gs) = line g ++ encode gs from List.flatMap_cons,
      List.length_append,List.length_cons,Nat.succ_mul]
    have h := line_le g
    omega

def probeInstructions (c : Probe p w) := c.before.length + c.test.length + c.oracle.length

def instructions (l : Listing p w) :=
  l.boot.length + (l.probes.map probeInstructions).sum + l.tail.length

theorem probes_lb (cs : List (Probe p w)) :
    2*(cs.map probeInstructions).sum ≤ (cs.map probePayload).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,probeInstructions,probePayload]
    have ha := encode_lb c.before
    have hb := encode_lb c.test
    have hc := encode_lb c.oracle
    omega

theorem probes_le (cs : List (Probe p w)) :
    (cs.map probePayload).sum ≤ (cs.map probeInstructions).sum * lineCap p w := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,probeInstructions,probePayload,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (encode_le c.before) (encode_le c.test)) (encode_le c.oracle)) ih

theorem payload_lb (l : Listing p w) : 2*instructions l ≤ payload l := by
  unfold payload instructions
  have hl := encode_lb l.boot
  have hr := encode_lb l.tail
  have hm := probes_lb l.probes
  omega

theorem payload_le (l : Listing p w) : payload l ≤ instructions l * lineCap p w := by
  simp only [payload,instructions,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (encode_le l.boot) (probes_le l.probes)) (encode_le l.tail)

theorem emit_lb (l : Listing p w) :
    4*instructions l + 4*l.probes.length + l.signal.val + 4 ≤ (emit l).length := by
  rw [emit_length]
  have := payload_lb l
  omega

theorem emit_bound (l : Listing p w) :
    (emit l).length ≤ 2*(instructions l * lineCap p w) + 4*l.probes.length + w + 4 := by
  have := payload_le l
  have := emit_le l
  omega

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
