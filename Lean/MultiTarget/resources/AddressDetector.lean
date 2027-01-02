import AddressBus
import AddressMeter
import AddressFragment
import WideReadMeter
import WideReadAll
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}
open Physical.HeaderGate (Along)
open AddressWire (Instr)
open AddressWire.Bridge.Raw (code realizes)
attribute [local irreducible] AddressWire.Bridge.exchange

variable (w q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (limit : ops.length ≤ q)
local notation "d" => finalLayout w q k z
local notation "N" => width p w u c q k
local notation "front" => prepareOps w q k z idx ops limit

/-- One evaluation, including preparation and the check after the
private read. The same listing is used for every coefficient vector. -/
def wired : List (Instr p (N+1)) :=
  (front).map Instr.legacy ++
    ((prefixOps d).map Instr.legacy ++ code (bus d) ++ (suffixOps d).map Instr.legacy)

local notation "out" => wired w q k z idx ops limit

def fromBits (p : Profile) (n : ℕ) (bs : List Bool) := (AddressWire.Binary.parse p n bs).getD []

theorem fromBits_encode (xs : List (Instr p (n+1))) :
    fromBits p n (AddressWire.Binary.encode xs) = xs := by simp [fromBits]

theorem wired_length :
    (out).length ≤ operations p w u c q + 6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p := by
  rw [wired]
  simp only [List.length_map,List.length_append,(AddressWire.Bridge.Raw.price (bus d) 0).1]
  have := length_bound w q k z idx ops limit
  dsimp only at this
  omega

theorem wired_bits :
    (AddressWire.Binary.encode out).length ≤
      (operations p w u c q + 6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p) *
        AddressWire.Binary.lineCap p N :=
  (AddressWire.Binary.encode_le _).trans (Nat.mul_le_mul_right _ (wired_length w q k z idx ops limit))

variable {t : ℕ} (coin : Coins p t) (T : Table p)

theorem wired_calls : (AddressWire.run out).calls = 2*u+1 := by
  have e := private_calls w q k z idx ops limit
  dsimp only at e
  have h : (AddressWire.run (code (bus d))).calls = 1 :=
    (AddressWire.Bridge.countsH (bus d).addr (bus d).reply
      (fun _ => 0 : Coins p 0)).1
  rw [Program.weighted_calls] at h
  simp only [Program.weighted_calls] at e
  rw [wired,Program.weighted_calls]
  erw [AddressWire.weighted_append,AddressWire.weighted_append,AddressWire.weighted_append]
  simp only [AddressWire.legacy_run,Program.weighted_reserve]
  omega

theorem wired_bill (t : ℕ) :
    AddressWire.bill t out ≤ time p w u c q t + 6*(p.secBytes*8) + 2*Figure5LimitedEncoding.bits p := by
  let coin : Coins p t := fun _ => 0
  have e := primitive_bound w q k z idx ops limit coin (fun _ => false) (fun _ => false)
  dsimp only at e
  rw [(WidePort.measured ..).2] at e
  have pay (xs : List (Op p (N+1))) :
      AddressWire.charge t (xs.map Instr.legacy) + 1 = blockPhysical t xs :=
    AddressWire.legacy_charge _ _
  rw [wired,AddressWire.bill,AddressWire.charge_append,AddressWire.charge_append,
    AddressWire.charge_append,AddressWire.Bridge.Raw.code,AddressWire.Bridge.chargeH]
  have := pay front
  have := pay (prefixOps d)
  have := pay (suffixOps d)
  omega

theorem wired_along :
    Along (Prod.mk (AddressWire.empty p)) (physical w u c q k z idx ops T limit coin)
      ((AddressWire.compile coin (fromBits p N (AddressWire.Binary.encode out))).run T) := by
  have local_ok (xs : List (Op p (N+1))) :=
    (AddressWire.Fragment.legacy (AddressWire.empty p) xs).physical coin T
  rw [fromBits_encode,wired,AddressWire.compile_append,AddressWire.compile_append,
    AddressWire.compile_append]
  exact (local_ok front).then_gate (((local_ok (prefixOps d)).then_gate
    (realizes (bus d) coin T)).then_gate (local_ok (suffixOps d)))

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
