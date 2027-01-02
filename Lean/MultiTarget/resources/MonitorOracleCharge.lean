import MonitorOracleMask

/-! Exact conjugation overhead. Only initialized address bits can
contribute. Neither packet length nor the size of the scan workspace
enters the additive cost of placing a lookup on the board. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n m w : ℕ}
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))

local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
namespace Compact
open Compact.Placement
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange
namespace OracleKernel
open PublicGen
open UniformCircuit.Routine.Streaming (Counter)
open MatrixOracle.Packed (PacketBits)
open Figure5LimitedEncoding (bits basis)
open AddressWire.Binary (encode encode_append)
local notation "In" => PacketBits p users caps
local notation "X" => ofFamily a sz
local notation "size" => placeWidth a sz
local notation "script" => UniformCircuit.Routine.Streaming.Script

namespace Start
open AddressWire.Mask (selected)

def weight (p : Profile) :=
  2*(selected (hdr p)).length + 3*(selected (priv p)).length + (selected (pub p)).length

theorem trace_length (p : Profile) (w x : ℕ) (v : Bits n) :
    (trace p w x v).length = (selected v).length := by
  rw [trace,Traces.start_length,List.length_map]

theorem mask_length : (startMask a sz j z).length = weight p := by
  rw [layout,marks]
  simp only [List.length_append,trace_length,weight]
  omega

theorem mask_charge (t : ℕ) : AddressWire.charge t (startMask a sz j z) = weight p :=
  (AddressWire.Mask.costs _ p t).1.trans (mask_length a sz j z)

theorem bound (v : Bits n) : (selected v).length ≤ n :=
  (List.length_filter_le _ _).trans List.length_finRange.le

theorem reply_blank (v : Bits n) (m : ℕ) :
    (selected (concat (v,fun _ : Fin m => false))).length ≤ n := by
  rw [split_selected,blank,List.map_nil,List.append_nil,List.length_map]
  exact bound v

theorem weight_bound (p : Profile) : weight p ≤ 3*keyBits p + 5*bits p := by
  have ht : (selected (pub p)).length ≤ keyBits p :=
    reply_blank (publicAddr p (SynthScan.idle p).1) (rowBits p)
  have hh : (selected (priv p)).length ≤ bits p :=
    reply_blank (privateAddr p (clear p).1) (p.secBytes*8)
  have hb : (selected (hdr p)).length ≤ keyBits p + bits p := by
    let y := (initial p 0).1
    change (selected (concat (concat (publicAddr p y.1.1,fun _ : Fin (rowBits p) => false),
      concat (privateAddr p y.2.1,fun _ : Fin (p.secBytes*8) => false)))).length ≤ _
    rw [split_selected,List.length_append,List.length_map,List.length_map]
    exact Nat.add_le_add (reply_blank _ _) (reply_blank _ _)
  unfold weight
  omega

end Start

open Start (weight mask_charge mask_length weight_bound)
open AddressWire (charge charge_append)
open QuantumLimitedBitCost

theorem scan_exact (t : ℕ) :
    charge t (scanFragment a sz j z).code =
      6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 + 2*weight p ∧
    (scanFragment a sz j z).code.length =
      6*rowBits p + 2*keyBits p + 1 + 2*weight p := by
  have c : charge t (scan a sz j).code = 6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 :=
    AddressWire.Bridge.chargeT (p:=p) (scanSrc a sz j) (scanDst a sz j) t
  have l : (scan a sz j).code.length = 6*rowBits p + 2*keyBits p + 1 :=
    AddressWire.Bridge.lengthT (p:=p) (scanSrc a sz j) (scanDst a sz j)
  rw [scan_placed,charge_append,charge_append,mask_charge,c,List.length_append,
    List.length_append,mask_length,l]
  omega

theorem direct_exact (t : ℕ) :
    charge t (directFragment a sz j z).code =
      6*(p.secBytes*8) + 2*bits p + (2*reversibleGates (basis p) (2*t)+p.secBytes*8) + 2*weight p ∧
    (directFragment a sz j z).code.length =
      6*(p.secBytes*8) + 2*bits p + 1 + 2*weight p := by
  have c : charge t (direct a sz j).code =
      6*(p.secBytes*8) + 2*bits p + (2*reversibleGates (basis p) (2*t)+p.secBytes*8) :=
    AddressWire.Bridge.chargeH (p:=p) (directSrc a sz j) (directDst a sz j) t
  have l : (direct a sz j).code.length = 6*(p.secBytes*8) + 2*bits p + 1 :=
    AddressWire.Bridge.lengthH (p:=p) (directSrc a sz j) (directDst a sz j)
  rw [direct_placed,charge_append,charge_append,mask_charge,c,List.length_append,
    List.length_append,mask_length,l]
  omega

/-- Including both conjugations, the seed swaps, and the charged
private primitive. The additive overhead is independent of the
number of source instructions and all scratch registers. -/
theorem placed_cost (t : ℕ) :
    charge t (scanFragment a sz j z).code ≤
      6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 + 2*(3*keyBits p+5*bits p) ∧
    charge t (directFragment a sz j z).code ≤
      6*(p.secBytes*8) + 2*bits p + queryWork t (bits p) + 2*(3*keyBits p+5*bits p) := by
  rw [(scan_exact a sz j z t).1,(direct_exact a sz j z t).1]
  have hw := weight_bound p
  have hq := hash_cost p t
  omega

end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
