import PublicGenExtract
import ReaderCompare

/-! Clock addresses for the initial selector layer. Both probe and
tick are clipped at the public replay limit, including for zero time. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Selector
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed UniformCircuit.Routine.Streaming
open Control.Structural (Pass)
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Pulse (encode clock stopAt)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 180000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable (x : Input) (d : ℕ)
local notation "In" => PacketBits x.p x.u x.c

def clockLimit : Counter In d (fun i _ _ => 4*x.q i) :=
  Address.number x d (4*Expr.q)

def offRank : Counter In d (fun i _ _ => Rank.position (encode (4*x.q i) .off)) :=
  (Counter.const 0).congr (by
    intro i z r _
    simp [Source.Adaptive.Readout.Pulse.encode])

def bootRank : Counter In d (fun i _ _ => Rank.position (encode (4*x.q i) .boot)) :=
  ((clockLimit x d).add (Counter.const 2)).congr (by
    intro i z r _
    simp [Source.Adaptive.Readout.Pulse.encode,Fintype.card_option,Fintype.card_fin])

def preRank (probe : List ℕ → ℕ) (idx : Counter In d (fun _ _ r => probe r)) :
    Counter In d (fun i _ r => Rank.position (encode (4*x.q i) (.pre (probe r)))) :=
  ((idx.minimum (clockLimit x d)).add (Counter.const 1)).congr (by
    intro i z r _
    simp [Source.Adaptive.Readout.Pulse.encode,stopAt])

def postRank (probe : List ℕ → ℕ) (idx : Counter In d (fun _ _ r => probe r)) :
    Counter In d (fun i _ r => Rank.position (encode (4*x.q i) (.post (probe r)))) :=
  ((preRank x d probe idx).add (bootRank x d)).congr (by
    intro i z r _
    simp [Source.Adaptive.Readout.Pulse.encode])

def clockRank (pass : List ℕ → Pass) (tick : List ℕ → ℕ)
    (phase : Counter In d (fun i _ r => Rank.position (encode (4*x.q i) (pass r))))
    (tickCounter : Counter In d (fun _ _ r => tick r)) :
    Counter In d (fun i _ r => Rank.position (clock (4*x.q i) (pass r) (tick r) 0)) :=
  let b := clockLimit x d
  let extent := b.add (Counter.const 1)
  ((extent.mul (tickCounter.minimum b)).add ((extent.mul extent).mul phase)).congr (by
    intro i z r _
    simp only [clock,Rank.position_pair,Fintype.card_prod,Fintype.card_fin,
      Rank.position_fin,stopAt,Nat.zero_min,Nat.zero_add])

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Selector
