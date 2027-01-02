import FreeFront
import FreeScan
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
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

open FreeDetect (Port clear)
abbrev Aux (p : Profile) (u : ℕ) := Bank p u × Port p × Port p

def zero (p : Profile) (u : ℕ) : Aux p u := (blank p u,clear p,clear p)

def introOrder (p : Profile) (u : ℕ) (X Y I : Type) :
    Bank p u × X × Y × Port p × Port p × Port p × I ≃
      Aux p u × Port p × X × Y × I where
  toFun | (b,x,y,v,r,s,i) => ((b,v,r),s,x,y,i)
  invFun | ((b,v,r),s,x,y,i) => (b,x,y,v,r,s,i)
  left_inv _ := rfl
  right_inv _ := rfl

def scanOrder (p : Profile) (u : ℕ) (I : Type) :
    Port p × Port p × Port p × Bank p u × I ≃ Aux p u × Port p × I where
  toFun | (v,r,s,b,i) => ((b,v,r),s,i)
  invFun | ((b,v,r),s,i) => (v,r,s,b,i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem passive_slot {e : I → K} {a : Shared.Circuit p I} {b : Program p K}
    {h : Tape p} {T : Table p} (ok : Along e (a.run T) (Assembly.gate h T b))
    (Y : Type) [Fintype Y] : Along (fun x : Y × I => (x.1,e x.2)) ((a.reserve Y).run T)
      (Assembly.gate h T (b.reserve Y)) := by
  rw [Shared.Circuit.reserve_run,Assembly.gate,Program.reserve_run]
  exact SynthReader.Ports.blocked ok Y
open QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open Coherent Coherent.Synth
open SynthField.Response (Addr Buf)
open FreeDetect (Port clear)
variable {u c d t : ℕ} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c]
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q)
    (z : Packet p u c) (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k)
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "S" => Coherent.Synth.Stack p w u q k l
local notation "P" => Coherent.Synth.Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)
local notation "X" => SynthScan.Scratch p M
local notation "A" => Aux p u × Port p × P

def prefixGate : Program p A :=
  move (introOrder p u X D S)
    ((((freeFront cx w q k l le z ok hk).reserve D).reserve X).reserve (Bank p u))

def suffixGate : Program p A :=
  move (scanOrder p u P) (((freeScan cx w q k l le z hk).reserve (Port p)).reserve (Port p))

def freeBody : Program p A :=
  .seq (prefixGate cx w q k l le z ok hk) (suffixGate cx w q k l le z hk)

theorem freeBody_ok (coin : Coins p t) (h : Tape p) (T : Table p)
    (he : PrivateCoins.eval coin = h) (ha : WidePort.answer coin = WidePort.specification h) :
    Along (fun x => (zero p u,clear p,x)) ((Coherent.Synth.body cx w q k l le coin z ok hk).run T)
      (Assembly.gate h T (freeBody cx w q k l le z ok hk)) := by
  have front := passive_slot (passive_slot (freeFront_ok cx w q k l le z ok hk coin h T ha) D) X
  have enter := chain (chain front (extra_ok _ (blank p u) h T))
    (move_ok (introOrder p u X D S) _ h T)
  have scan := chain (chain (freeScan_ok cx w q k l le z hk coin h T he)
    (extra_ok _ (clear p) h T)) (extra_ok _ (clear p) h T)
  have finish := chain scan (move_ok (scanOrder p u P) _ h T)
  exact enter.then_gate finish

theorem freeBody_calls : (freeBody cx w q k l le z ok hk).calls = 4*u+10 := by
  rw [freeBody,Program.calls,prefixGate,move_calls,suffixGate,move_calls]
  erw [Program.reserve_calls,Program.reserve_calls,Program.reserve_calls,Program.reserve_calls,
    Program.reserve_calls,freeFront_calls,freeScan_calls,Nat.add_comm 10]

end
end Frodo.Security.SeedOnly.UniformGate.Free
