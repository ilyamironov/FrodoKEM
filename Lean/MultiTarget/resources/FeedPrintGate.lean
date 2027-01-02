import RoutePlacePrint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open UniformCircuit.Routine.Streaming
open AddressWire.Binary (encode encode_append)
variable {p : Profile} {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d : ℕ} {w : ℕ → ℕ}
    {u v t : ∀ j, X j → List ℕ → Fin (w j+1)}

def flipPrint (a : Counter input d (fun j x r => (u j x r).val)) :
    Script input d (fun j x r => encode (p:=p) [.legacy (.localGate (.x (u j x r)))]) :=
  printLocals (p:=p) (w:=w) (g:=fun j x r => [.x (u j x r)])
    (Indexed.single a (Counter.const 0) (Counter.const 0)
      (Read.const (Assembler.literal (p:=p) .flip)))

def ccxPrint (a : Counter input d (fun j x r => (u j x r).val))
    (b : Counter input d (fun j x r => (v j x r).val))
    (c : Counter input d (fun j x r => (t j x r).val)) :
    Script input d (fun j x r => encode (p:=p)
      [.legacy (.localGate (.ccx (u j x r) (v j x r) (t j x r)))]) :=
  printLocals (p:=p) (w:=w) (g:=fun j x r => [.ccx (u j x r) (v j x r) (t j x r)])
    (Indexed.single a b c (Read.const (Assembler.literal (p:=p) .ccx)))

/-- A fixed profile supplies a fixed, ordered set of bit positions. -/
def blockPrint {m : ℕ}
    {g : ∀ j, X j → List ℕ → Fin m → AddressWire.Instr p (w j+1)}
    (one : ∀ k, Script input d (fun j x r => encode [g j x r k])) :
    (ks : List (Fin m)) → Script input d (fun j x r => encode (ks.map (g j x r)))
  | [] => Script.fixed []
  | k :: ks => ((one k).append (blockPrint one ks)).congr (by
      intro j x r _
      exact (encode_append [g j x r k] (ks.map (g j x r))).symm)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
