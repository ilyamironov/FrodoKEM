import SynthLayout
import WideTurnSpace
import WideReadPoly
import CoherentPayloadWidth
import MonitorWork
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize Step)
open Wide.Common (layout)
open Wide.Common.Direct (execute)
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ}
    (coin : Coins p t) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "H" => PrivateCoins.eval coin
local notation "E" => layout cx w q S l le
local notation "B" => 2*(q+q)+1

open Figure5LimitedEncoding (bits)
open WidePort.Sparse (spaceBound)
open WideRead.Board (reserve)
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

def allocation (p : Profile) (w u c q k t : ℕ) :=
  (2*(q+q)+2) + ((keyBits p + rowBits p + (2*(q+q)+2)) +
    ((1+addressWidth p) + (Fintype.card (Pins.Code p w u q) +
      (rowBits p + spaceBound (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
        (rowBits p) (bits p) w q k t (reserve p w u c q)))))

theorem product {X Y : Type} [Fintype X] [Fintype Y] {r s : ℕ}
    (a : Storage.bits X ≤ r) (b : Storage.bits Y ≤ s) :
    Storage.bits (X × Y) ≤ r+s := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,Fintype.card_prod]
  have each {Z : Type} [Fintype Z] {n : ℕ} (h : Storage.bits Z ≤ n) : Fintype.card Z ≤ 2^n :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h)
  exact Nat.mul_le_mul (each a) (each b)

theorem word_size (X : Type) [Fintype X] [DecidableEq X] : Storage.bits (X → Bool) ≤ Fintype.card X := by
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_fun,Fintype.card_bool]

theorem bits_size (n : ℕ) : Storage.bits (Bits n) ≤ n := (word_size _).trans_eq (Fintype.card_fin n)

theorem width (p : Profile) (w u c q k t : ℕ) :
    Storage.bits (Assembly.Joint (q+q) (Hardware p w u q k (reserve p w u c q))) ≤
      allocation p w u c q k t := by
  let m := 2*(q+q)+2
  let L := reserve p w u c q
  let N := BitSparse.width p w q (reserveSize p w q k)+1
  let J := Coherent.Space p w q k L
  have port : Storage.bits (Shared.Address p) ≤ keyBits p := by
    apply Nat.clog_le_of_le_pow
    have h := Fintype.card_le_of_injective _ (publicAddr p).injective
    simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h
  have aux : Storage.bits (SynthScan.Scratch p m) ≤ keyBits p + rowBits p + m :=
    product (product port (bits_size _)) (bits_size _)
  have address : Storage.bits (Val (addressWidth p) → Bool) ≤ 1+addressWidth p := by
    simpa [Val] using word_size (Val (addressWidth p))
  have work : Storage.bits J ≤ (L+1) + (portWidth p + (Wide.span p N+1)) :=
    product (bits_size _) (UniformGate.width p _)
  have use := WidePort.Sparse.extended_footprint p w q k t L
  dsimp only at use
  have total := work.trans ((show (L+1) + (portWidth p + (Wide.span p N+1)) ≤
      (L+1) + (portWidth p + (Wide.span p N+1) + (portWidth p+1) +
        PrivateCoins.seedBits t (bits p) + Horner.scratch p (2*t)) by omega).trans use)
  refine (Assembly.joint_bits _ _).trans (Nat.add_le_add ?_ (product aux
    (product address (product (word_size _) (product (bits_size _) total)))))
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

variable {P : ℕ → Profile} {U C W Q K D : ℕ → ℕ}
    (hu : Poly U) (hc : Poly C) (hw : Poly W) (hq : Poly Q)
    (hk : Poly K) (hd : Poly D)
    (hf : Poly fun i => 8 * (P i).secBytes)
    (hs : Poly fun i => 8 * (P i).seedSEBytes)
    (hz : Poly fun i => 8 * (P i).saltBytes)
    (hr : Poly fun i => rowBits (P i)) (ha : Poly fun i => bits (P i))
    (hl : Poly fun i => Source.latchWidth (P i)) (hb : Poly fun i => Source.replyWidth (P i))
    (he : Poly fun i => addressWidth (P i))

include hu hc hw hq hk hd hf hs hz hr ha hl hb he in
theorem allocation_poly :
    Poly fun i => allocation (P i) (W i) (U i) (C i) (Q i) (K i) (D i) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have four := Poly.const 4
  have eight := Poly.const 8
  have field : Poly (fun i => (P i).secBytes*8) := by simpa only [Nat.mul_comm 8] using hf
  have salt : Poly (fun i => (P i).saltBytes*8) := by simpa only [Nat.mul_comm 8] using hz
  have port : Poly (fun i => portWidth (P i)) :=
    ((one.add (hs.add hs)).add hr).add (ha.add field)
  obtain ⟨ctrlWidth,_,ctrlSpace⟩ := WideRead.Board.controller_poly hu hc hw hq hl hb he
  have nodes := ((hu.mul hc).mul (((eight.mul ha).add (four.mul field)).add (Poly.const 18))).add one
  have slot := (two.mul ((((field.add hf).add salt).add hl).add field)).add (Poly.const 11)
  have users := hu.mul (((hu.mul hc).mul (slot.add one)).add two)
  have checkP := (two.mul ((users.add ((hw.add one).mul two)).add four)).add one
  have addr := ha.mul ((two.mul ((hu.mul two).add one)).add one)
  have det := ha.add (((three.mul addr).add two).add ((three.mul checkP).add two))
  have tail := ctrlWidth.add (one.add (field.add (ctrlSpace.add ((nodes.add one).add det))))
  have bus := WidePort.Sparse.space_poly hs hf hz hr ha hw hq hk hd ((hu.mul field).add tail)
  have payload := Pulse.Payload.varying port hs hl he hf hw hu (four.mul hq)
  have m := (two.mul (hq.add hq)).add two
  exact m.add ((((one.add (hs.add hs)).add hr).add m).add
    ((one.add he).add (payload.add (hr.add bus))))

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
