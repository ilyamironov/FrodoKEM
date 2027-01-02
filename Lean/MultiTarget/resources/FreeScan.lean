import FreeBank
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

local notation "rs" => bankRows p w u q k l

def uncode (b : Bank p u) := fun i => (BitRecord.Reply.bitsOf p).symm (b i)

theorem uncode_digest (h : Tape p) :
    uncode (digest z h) = (splitTape p h).1 ∘ z.1.keys := by
  funext i
  exact (BitRecord.Reply.bitsOf p).symm_apply_apply _

def scanning : Family p (Bank p u) P :=
  let arg (s : S) := operand (w:=w) z (dec s.1)
  let check := fun b : Bank p u => SynthScan.flags z.1.keys z.2 (fun _ => uncode b)
    (fun s => (arg s).1) (fun s => (arg s).2.1) (fun s => (arg s).2.2) rs
  let g := gather (a:=addressWidth p) (SynthScan.seeds rs) check (List.finRange M)
  let f := SynthScan.mask cx rs
  let probe : Family p (Bank p u) P :=
    .seq g (.const (.fixed (SynthScan.invert (SynthScan.write (p:=p) f) (SynthScan.write_inv f))))
  .seq probe (.seq (.const (.fixed (Coherent.Synth.record (u:=u) w q k l le hk))) (.inv probe))

theorem branch_scan (coin : Coins p t) :
    (scanning cx w q k l le z hk).branch (digest z (PrivateCoins.eval coin)) =
      scan cx w q k l le coin z hk := by
  simp only [scanning,Family.branch]
  erw [branch_gather]
  erw [uncode_digest]
  rfl

def freeScan : Program p (Port p × Bank p u × P) :=
  stage z (.block ((scanning cx w q k l le z hk).join.reserve (Port p)))

theorem freeScan_ok (coin : Coins p t) (h : Tape p) (T : Table p)
    (he : PrivateCoins.eval coin = h) :
    Along (embed p u) ((scan cx w q k l le coin z hk).run T)
      (gate h T (freeScan cx w q k l le z hk)) := by
  subst h
  apply stage_ok
  rw [← branch_scan]
  exact chain (i:=Prod.mk (digest z (PrivateCoins.eval coin))) (j:=Prod.mk (clear p))
    (Family.along _ _ T) (spectator _ _ T)

theorem freeScan_calls : (freeScan cx w q k l le z hk).calls = 4*u := by
  rw [freeScan,stage_calls,Program.calls,Nat.zero_add]

end
end Frodo.Security.SeedOnly.UniformGate.Free
