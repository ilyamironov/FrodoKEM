import PublicGenSelector

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing fields)
open private Binary.framed from PublicGenBinary
open Assembler (literal)
variable {p : Profile} {U C W : ℕ → ℕ} {d n : ℕ}

private def castRow : {n : ℕ} → 0 < n → List (Local (Header p) n) →
    List (Local (Header p) (n-1+1))
  | _+1,_,xs => xs

private theorem erase_cast (h : 0 < n) (xs : List (Local (Header p) n)) :
    (castRow h xs).map fields = xs.map erase := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem bits_cast (h : 0 < n) (xs : List (Local (Header p) n)) :
    SynthReader.bits ((castRow h xs).map Op.localGate) =
      SynthReader.bits (xs.map Op.localGate) := by
  cases n with
  | zero => omega
  | succ n => rfl

def localStream (h : ∀ i, 0 < W i)
    (g : ∀ i, Packet p (U i) (C i) → List ℕ → List (Local (Header p) (W i)))
    (b : Indexed (PacketBits p U C) d (missing p) (fun i z r => (g i z r).map erase)) :
    Script (PacketBits p U C) d (fun i z r => SynthReader.bits ((g i z r).map Op.localGate)) :=
  let g' : PulseEmit.Program p U C (fun i => W i-1) := fun i z r => castRow (h i) (g i z r)
  let body := Binary.emit (g:=g') (b.congr (fun i z r _ => (erase_cast (h i) (g i z r)).symm))
  let start := Script.fixed (input:=PacketBits p U C) (d:=d)
    (Demand.Binary.encode (p:=p) [literal .boot])
  let stop := Script.fixed (input:=PacketBits p U C) (d:=d)
    (Demand.Binary.encode (p:=p) [literal .reset,literal .tail,literal .reset])
  ((start.append body).append stop).congr (fun i z r _ =>
    (Binary.framed ((g' i z r).map Op.localGate)).trans (bits_cast (h i) (g i z r)))

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
