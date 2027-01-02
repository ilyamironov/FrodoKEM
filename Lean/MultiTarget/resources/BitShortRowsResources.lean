import BitShortRowsPhysical

/-! Resources for the digest layer, given a serial packet. We sum the
costs of the printer, the six unary generators, external bit reads,
the retained seed and the elementary operations of the amplified
monitor. The space sum includes machine storage, the seed, registers
and reversible Horner scratch. It excludes producing the packet and
the internals of IETF decoding and typed-list construction. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Figure5LimitedEncoding (bits)

def packetBits (p : Profile) (cache : Bool) (u c : ℕ) :=
  inputSize p u c + if cache then u*(p.n*(p.n*p.d)) else 0

variable (p : Profile) (plus : Bool) (w n : ℕ)

def printTime :=
  steps p plus n + (widthGen p plus w).time n + (boundGen p plus).time n +
    (bitsGen p plus).time n + (instructionGen p plus 0).time n +
    (instructionGen p plus 1).time n + (instructionGen p plus 7).time n

def printSpace (a : ℕ) :=
  (machine p plus).space n a (steps p plus n) +
    (widthGen p plus w).space n 0 + (boundGen p plus).space n 0 +
    (bitsGen p plus).space n 0 + (instructionGen p plus 0).space n 0 +
    (instructionGen p plus 1).space n 0 + (instructionGen p plus 7).space n 0

theorem print_poly {a : ℕ → ℕ} (ha : Poly a) :
    Poly (printTime p plus w) ∧ Poly (fun i => printSpace p plus w i (a i)) := by
  have out : Poly (fun i => (machine p plus).space i (a i) (steps p plus i)) :=
    (uniform p plus false (fun _ => 0)).space_poly ha
  have z := Poly.const 0
  exact ⟨((((((time_poly p plus).add (widthGen p plus w).polynomial).add
    (boundGen p plus).polynomial).add (bitsGen p plus).polynomial).add
    (instructionGen p plus 0).polynomial).add (instructionGen p plus 1).polynomial).add
    (instructionGen p plus 7).polynomial,
    (((((out.add ((widthGen p plus w).space_poly z)).add
    ((boundGen p plus).space_poly z)).add ((bitsGen p plus).space_poly z)).add
    ((instructionGen p plus 0).space_poly z)).add ((instructionGen p plus 1).space_poly z)).add
    ((instructionGen p plus 7).space_poly z)⟩

def chargedTime (d j : ℕ) :=
  printTime p plus w n + dataSize p (users plus n) + seedBits d (bits p) +
    primitives p (users plus n) w d j

def chargedSpace (a t d : ℕ) :=
  let v := Rows.slots p (users plus n)+w
  printSpace p plus w n a + seedBits d (bits p) +
    (2*t+2+2*(portWidth p+(v+1))+(portWidth p+1)) + Horner.scratch p (2*d)

theorem measured_cost {c : ℕ} (cache : Bool) (z : Packet p (users plus n) c)
    (d j t : ℕ) :
    let u := users plus n
    let bs := output plus n cache z
    let v := Rows.slots p u+w
    match expanded p u w bs with
    | none => False
    | some xs =>
      printTime p plus w n + (decode p u w bs).2 + seedBits d (bits p) +
        physical v t d j xs = chargedTime p plus w n d j ∧
      chargedSpace p plus w n (serial cache z).length t d ≤
        printSpace p plus w n (packetBits p cache u c) + seedBits d (bits p) +
          unitCost p t v d := by
  rw [printed]
  dsimp only
  rw [expanded_eq]
  refine ⟨?_,?_⟩
  · rw [roundtrip,physical_exact]
    rfl
  · rw [serial_exact,chargedSpace,unitCost,Nat.add_assoc]
    have sq := (Horner.scratch_bound p (2*d)).trans
      (show QuantumLimitedBitCost.reversibleGates (Figure5LimitedEncoding.basis p)
         (2*d) ≤ queryWork d (bits p) from by have := hash_cost p d; omega)
    exact Nat.add_le_add_left (Nat.add_le_add (physical_space p t _) sq) _

theorem preservation (cache : Bool) {caps ts ds js : ℕ → ℕ}
    (hc : Poly caps) (ht : Poly ts) (hd : Poly ds) (hj : Poly js) :
    Poly (fun i => chargedTime p plus w i (ds i) (js i)) ∧
    Poly (fun i => chargedSpace p plus w i
      (packetBits p cache (users plus i) (caps i)) (ts i) (ds i)) := by
  have hu : Poly (users plus) := Poly.size.add (Poly.const _)
  have hp : Poly (fun i => packetBits p cache (users plus i) (caps i)) := by
    cases cache
    · exact (inputSize_poly p hu hc).add (Poly.const 0)
    · exact (inputSize_poly p hu hc).add (hu.mul (Poly.const _))
  obtain ⟨pr,sp⟩ := print_poly p plus w hp
  obtain ⟨query,seed⟩ := finite_coins hd (Poly.const (bits p))
  have len : Poly (fun i => dataSize p (users plus i)) :=
    (hu.mul (Poly.const _)).add (Poly.const _)
  have wires : Poly (fun i => Rows.slots p (users plus i)+w) :=
    (hu.mul (Poly.const _)).add (Poly.const _)
  have cost := (polynomial p hu (Poly.const w) hd hj).2
  refine ⟨((pr.add len).add seed).add cost,?_⟩
  have regs := (rate_poly p ht wires).of_le
    (fun i => physical_space p (ts i) (Rows.slots p (users plus i)+w))
  have scratch := query.of_le (fun i => (Horner.scratch_bound p (2*ds i)).trans
    (show QuantumLimitedBitCost.reversibleGates (Figure5LimitedEncoding.basis p)
       (2*ds i) ≤ queryWork (ds i) (bits p) from by have := hash_cost p (ds i); omega))
  exact ((sp.add seed).add regs).add scratch

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
