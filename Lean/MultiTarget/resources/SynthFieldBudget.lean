import SynthFieldEndpoint
import SynthFieldPrice
import Preservation

/-! Explicit bit and primitive bounds for the response device. The resident
data width includes the header, visible reply, sparse table and log. The
additional banks include one-hot controls, pre-serialized public keys,
fallbacks, the request and selection inputs, both copies of the private
stack and the reversible evaluator. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n a u t c k m : ℕ}

theorem record_poly {b : ℕ → ℕ} (hb : Poly b) : Poly fun j => BitRecord.gateBound (b j) :=
  (Poly.const 78).mul (((Poly.const 11).mul hb).add (Poly.const 6))

theorem operand_poly {b : ℕ → ℕ} (hb : Poly b) : Poly fun j => Operand.price (b j) :=
  let load := (Poly.const 78).mul (((Poly.const 5).mul hb).add (Poly.const 3))
  ((Poly.const 2).mul load).add (record_poly ((Poly.const 1).add hb))

namespace Response

def space (users field address rounds resident : ℕ) :=
  resident + (17*field + 12) +
    (users + users*(address+field)) + (5*address + 1) + 5*field +
    2*seedBits rounds address + queryWork rounds address

theorem footprint (p : Profile) (users n a rows k t : ℕ) :
    let b := 8*p.secBytes
    let r := bits p
    let resident := portWidth p + width n b a rows k
    portWidth p + width (Operand.prefixSize b n) b a rows k +
      (users + users*(r+b)) + (5*r+1) + 5*b + 2*seedBits t r + Horner.scratch p (2*t) ≤
        space users b r t resident := by
  intro b r resident
  have h := Horner.scratch_bound p (2*t)
  have hh := hash_cost p t
  rw [Operand.wires,space]
  unfold resident r
  omega

theorem charged (z : Packet p u c) (coin : Coins p t) (i : Fin u) (ct : Source.Cipher p)
    (x : Option (Derive p)) (n a rows k fee : ℕ)
    (hk : BitRecord.aux (1+8*p.secBytes) ≤ k) (b : Field p) :
    work z coin i ct x + blockPhysical fee (Wide.emit (Operand.circuit p (bytes _ b) n a rows hk))
      ≤ limit u (8*p.secBytes) (bits p) t := by
  rw [Primitive.widen (operand_primitive p (bytes _ b) n a rows hk),Placement.physical_lift]
  exact work_bound z coin i ct x n a rows k fee hk b

theorem polynomial {users field address rounds resident : ℕ → ℕ}
    (hu : Poly users) (hb : Poly field) (ha : Poly address)
    (ht : Poly rounds) (hr : Poly resident) :
    Poly (fun j => limit (users j) (field j) (address j) (rounds j)) ∧
    Poly (fun j => space (users j) (field j) (address j) (rounds j) (resident j)) := by
  have hc := finite_coins ht ha
  have one := Poly.const 1
  have two := Poly.const 2
  have five := Poly.const 5
  have six := Poly.const 6
  have bill := ((two.mul hu).mul (ha.add hb)).add (six.mul hb)
  have calls := six.mul ((two.mul ha).add hc.1)
  have base := hr.add (((Poly.const 17).mul hb).add (Poly.const 12))
  have pins := hu.add (hu.mul (ha.add hb))
  have requests := ((five.mul ha).add one)
  have data := ((base.add pins).add requests).add (five.mul hb)
  exact ⟨((bill.add calls).add (operand_poly hb)).add one,
    (data.add (two.mul hc.2)).add hc.1⟩

end Response
end
end Frodo.Security.SeedOnly.UniformGate.SynthField
