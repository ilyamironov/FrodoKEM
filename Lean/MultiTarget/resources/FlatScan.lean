import FlatMatch
import FlatEmit
import FlatMatchPick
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

def pickPlan (p : Profile) {m : ℕ} (v : Bool ⊕ Fin m) :=
  Sum.elim (Formula.bit (formulaGates p)) (fun l : Fin m => Formula.leaf (formulaGates p) l.val) v

theorem pick_at {J : Type} (src : Fin m ⊕ J → ℕ) (ok : ∀ k, src (.inl k) = k.val)
    (v : Bool ⊕ Fin m) :
    pickPlan p v = plan p src (BitRecord.pick v) := by
  cases v with
  | inl => rfl
  | inr k => exact congrArg (Formula.leaf G) (ok k).symm

def pickScan {v : ∀ n, X n → List ℕ → Bool ⊕ Fin m} (val : Read input d v) :
    Scanned input d Z (fun n x r => pickPlan p (v n x r)) := by
  refine Scanned.select (arms:=fun v _ _ _ => pickPlan p v) val ?_
  rintro (b|k)
  · exact Scanned.bit G (Read.const b)
  · exact Scanned.leaf G (Counter.const k.val)

def equalScan {f : ∀ n, Format m (b n)}
    (count : Counter input d (fun n _ _ => b n)) (idx : Counter input d i)
    (cell : Read input (d+2) (fun n _ r => getFormat (f n) (atReg 1 r))) :
    Scanned input d Z (fun n x r =>
      plan p (flagSrc m (b n) (i n x r)) (BitRecord.matchesWord (f n) (List.finRange (b n)))) := by
  let bit := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let pin := (Counter.const m).add (bit.add ((count.mul idx).weakenBy 2))
  refine matchesReader p (src:=fun n x r => flagSrc m (b n) (i n x r)) (f:=f)
    count pin (pickScan p cell) (by intros; rfl) ?_
  intro n x r _ k
  change pickPlan p (getFormat (f n) k.val) = _
  rw [getFormat,dite_eq_left k.isLt]
  exact pick_at p _ (fun _ => rfl) _

def testScan {f : ∀ n, Format m (b n)}
    (count : Counter input d (fun n _ _ => b n)) (idx : Counter input d i)
    (cell : Read input (d+2) (fun n _ r => getFormat (f n) (atReg 1 r))) :
    Scanned input d Z (fun n x r => plan p (flagSrc m (b n) (i n x r)) (BitRecord.flag (f n) ())) :=
  let zeros := equalScan p (m:=m) (f:=fun _ _ => .inl false) count idx
    ((Read.const (.inl false)).congr (by intros; simp [getFormat]))
  Scanned.lut G (Read.const (fun a c _ => a || c)) zeros
    (equalScan p (f:=f) count idx cell) (Scanned.bit G (Read.const false))

def listedReader {e : ∀ n, X n → List ℕ → Formula.Plan (Token p)}
    {base dst : ∀ n, X n → List ℕ → ℕ} (scan : Scanned input d Z e)
    (pos : Counter input d base) (out : Counter input d dst) :
    Indexed input d Z (fun n x r => listed p (e n x r) (base n x r) (dst n x r)) :=
  scan.finish G (scan.bank pos out) out reverseTag rfl


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
