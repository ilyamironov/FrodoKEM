import SynthWrite
import SynthScanCost

/-! Prices for the two sparse probes in the selected-instruction body.
The decoded operands, one-hot user, digests, keys and cached matrices
are inputs. The history transposition between the probes is separate. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
variable {p : Profile} {d u c t : ℕ}
variable [LinearOrder (Derive p)] [NeZero u] [NeZero c]
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q)
    (coin : Coins p t) (T : Table p) (z : Packet p u c) (hk : SynthField.need p w ≤ k)
local notation "G" => Prod.fst (Wire.splitTape p (PrivateCoins.eval coin))
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "K" => Stack p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)
local notation "rs" => bankRows p w u q k l
local notation "limit" => SynthScan.probeTime p.n p.d (8*p.seedSEBytes) (8*p.secBytes)
  (8*p.saltBytes) u M (addressWidth p)

/-- Reversible test, seed transfers and prefix work for the actual
instruction, using the same packed slots and hit flags as the probe. -/
def probeWork (x : K) (dst : D) : ℕ :=
  let arg := operand (w:=w) z (dec x.1)
  let ans := fun i => publicCode p (.inr (T .enc (SynthScan.seeds rs x i)))
  let b := SynthScan.hit (SynthScan.seeds rs) (checks w q k l coin z) T x
  SynthScan.traverse z.1.keys z.2 (G ∘ z.1.keys) arg.1 arg.2.1 arg.2.2 (rs x)
    ans (List.finRange M) + (SynthScan.spread cx M (rs x) b false dst).work

local notation "work" => probeWork cx w q k l coin T z

theorem probe_time_limit (x : K) (dst : D) (a b : ℕ) :
    (probe cx w q k l coin z).queries*a + work x dst*b ≤ limit a b := by
  let arg := fun s : K => operand (w:=w) z (dec s.1)
  exact SynthScan.probe_time_limit cx z.1.keys z.2 (fun _ => G ∘ z.1.keys)
    (fun s => (arg s).1) (fun s => (arg s).2.1) (fun s => (arg s).2.2) rs T x dst a b

/-- Both directions, allowing different basis inputs on either side of
the record operation. Its shared-query count is zero. -/
theorem scan_time_pair (x y : K) (dst dst' : D) (a b : ℕ) :
    (scan cx w q k l le coin z hk).queries*a + (work x dst + work y dst')*b ≤
      2 * limit a b := by
  let n := (probe cx w q k l coin z).queries
  change (n+(0+n))*a + _ ≤ _
  rw [Nat.zero_add, Nat.add_mul, Nat.add_mul, Nat.add_add_add_comm, two_mul]
  exact Nat.add_le_add (probe_time_limit cx w q k l coin T z x dst a b)
    (probe_time_limit cx w q k l coin T z y dst' a b)

theorem scan_time_limit (x : K) (dst : D) (a b : ℕ) :
    (scan cx w q k l le coin z hk).queries*a + 2 * work x dst*b ≤
      2 * limit a b := by
  rw [two_mul (work x dst)]
  exact scan_time_pair cx w q k l le coin T z hk x x dst dst a b

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
