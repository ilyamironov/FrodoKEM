import FlatScan
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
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
open Routed.Joint.Switch.Focus (missing plan formulaGates fields indexedEmit)

open Routed.Joint.Switch.Focus (reverseTag)
open Formula (Scanned)
open BitRecord (Format)
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d m : ℕ}
    {b h : ℕ → ℕ} {i : ∀ n, X n → List ℕ → ℕ}
    (p : Profile)
local notation "G" => formulaGates p
local notation "Z" => missing p

def bitReader {k : ∀ n, X n → List ℕ → ℕ} {v : ∀ n, X n → List ℕ → Bool ⊕ Fin m}
    (bits : Counter input d (fun n _ _ => b n)) (rows : Counter input d (fun n _ _ => h n))
    (idx : Counter input d i) (num : Counter input d k) (val : Read input d v) :
    Indexed input d Z (fun n x r => bitList p (v n x r) (b n) (h n) (i n x r) (k n x r)) := by
  let bank := rows.mul bits
  let pos := (Counter.const m).add (bank.add (Counter.const 1))
  let tag := (Counter.const m).add (bank.add (Counter.const 0))
  let dst := (Counter.const m).add (num.add (bits.mul idx))
  let off := Scanned.bit G (input:=input) (d:=d) (zero:=Z) (Read.const false)
  let gate := Scanned.lut G (Read.const (fun a c _ => a && c))
    (Scanned.leaf G tag) (pickScan p val) off
  refine (listedReader p gate pos dst).congr ?_
  intro n x r _
  rw [pick_at p (maskSrc m (b n) (h n)) (fun _ => rfl)]
  rfl

def rowReader {f : ∀ n, Format m (b n)}
    (bits : Counter input d (fun n _ _ => b n)) (rows : Counter input d (fun n _ _ => h n))
    (idx : Counter input d i)
    (val : Read input (d+2) (fun n _ r => getFormat (f n) (atReg 1 r))) :
    Indexed input d Z (fun n x r => listing p (f n) (h n) (i n x r)) := by
  let bank := rows.mul bits
  let pos := (Counter.const m).add (bank.add (Counter.const 1))
  let tag := (Counter.const m).add (bank.add (Counter.const 0))
  let flag := listedReader p (testScan p (f:=f) bits idx val) pos tag
  let k := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let line := bitReader p (bits.weakenBy 2) (rows.weakenBy 2) (idx.weakenBy 2) k val
  refine ((flag.append (Indexed.loop bits line)).append flag).congr ?_
  intro n x r _
  unfold listing across
  refine congrArg₂ List.append (congrArg₂ List.append rfl
    (congrArg List.flatten (congrArg List.ofFn ?_))) rfl
  funext j
  change bitList p (getFormat (f n) j.val) _ _ _ _ = _
  rw [getFormat,dite_eq_left j.isLt]
  rfl

def recordReader {f : ∀ n, Format m (b n)}
    (bits : Counter input d (fun n _ _ => b n)) (rows : Counter input d (fun n _ _ => h n))
    (idx : Counter input d i)
    (val : Read input (d+2) (fun n _ r => getFormat (f n) (atReg 1 r))) :
    Indexed input d Z (fun n x r =>
      if e : i n x r < h n then
        (record (Header p) (f n) (⟨i n x r,e⟩ : Fin (h n))).map
          (Routed.Joint.Switch.Focus.fields (w:=lastWire m (b n) (h n)))
      else []) := by
  refine (UniformCircuit.Routine.Streaming.Indexed.choose (Read.lt idx rows) (rowReader p (f:=f) bits rows idx val) Indexed.nil).congr ?_
  intro n x r _
  split
  · rename_i e
    have l := of_decide_eq_true e
    rw [dite_eq_left l,record_fields]
  · rename_i e
    rw [dite_eq_right (by simpa using e)]


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
