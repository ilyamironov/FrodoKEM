import FlatFormat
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

open Routed.Joint.Switch.Focus (reverseTag plan_size fields_emit)
open BitRecord (Format)
variable {m b h : ℕ}

abbrev lastWire (m b h : ℕ) := m + (h*b + (1+(3*BitRecord.budget b+1)))

def flagSrc (m b i : ℕ) : Fin m ⊕ Fin b → ℕ :=
  Sum.elim Fin.val (fun k => m+(k.val+b*i))

def maskSrc (m b h : ℕ) : Fin m ⊕ Unit → ℕ :=
  Sum.elim Fin.val (fun _ => m+(h*b+0))

def listed (p : Profile) (e : Formula.Plan (Token p)) (base dst : ℕ) :=
  Formula.finish (formulaGates p) reverseTag e (Formula.bank base dst e.size) dst

def testList (p : Profile) (f : Format m b) (h i : ℕ) :=
  listed p (plan p (flagSrc m b i) (BitRecord.flag f ())) (m+(h*b+1)) (m+(h*b+0))

def bitList (p : Profile) (v : Bool ⊕ Fin m) (b h i k : ℕ) :=
  listed p (plan p (maskSrc m b h)
    (.lut (fun a c _ => a && c) (.var (.inr ())) (BitRecord.pick v) (.bit false)))
    (m+(h*b+1)) (m+(k+b*i))

def listing (p : Profile) (f : Format m b) (h i : ℕ) :=
  testList p f h i ++
    (List.ofFn (fun k : Fin b => bitList p (f k) b h i k.val)).flatten ++
    testList p f h i

private theorem flag_fields (p : Profile) (f : Format m b) (i : Fin h) :
    ((BitRecord.mark f i).emit (Header p)).map
      (Routed.Joint.Switch.Focus.fields (w:=lastWire m b h)) = testList p f h i.val := by
  have ord : (Finset.univ : Finset Unit).toList = [()] := by
    rw [show (Finset.univ : Finset Unit) = {()} by ext; simp]
    simp
  rw [StructPort.Route.Layer.emit,ord,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    StructPort.Route.Layer.issue]
  erw [fields_emit (p:=p) (w:=lastWire m b h) _ _ _ _ (m+(h*b+1)) (by
    intro k
    change m + (h*b + (1+k.val)) = _
    omega)]
  unfold testList listed
  rw [plan_size]
  have src : (fun x => ((BitRecord.mark f i).src x).val) = flagSrc m b i.val := by
    funext k
    cases k <;> rfl
  rw [src]
  rfl

private theorem bit_fields (p : Profile) (f : Format m b) (i : Fin h) (k : Fin b) :
    ((BitRecord.applyMask f i).issue (Header p) k).map
      (Routed.Joint.Switch.Focus.fields (w:=lastWire m b h)) = bitList p (f k) b h i.val k.val := by
  rw [StructPort.Route.Layer.issue]
  erw [fields_emit (p:=p) (w:=lastWire m b h) _ _ _ _ (m+(h*b+1)) (by
    intro t
    change m + (h*b + (1+t.val)) = _
    omega)]
  unfold bitList listed
  rw [plan_size]
  have src : (fun x => ((BitRecord.applyMask f i).src x).val) = maskSrc m b h := by
    funext l
    cases l <;> rfl
  rw [src]
  rfl

theorem record_fields (p : Profile) (f : Format m b) (i : Fin h) :
    (record (Header p) f i).map (Routed.Joint.Switch.Focus.fields (w:=lastWire m b h)) =
      listing p f h i.val := by
  erw [record,List.map_append,List.map_append,flag_fields]
  simp only [List.finRange,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,
    listing]
  refine congrArg₂ List.append (congrArg₂ List.append rfl (congrArg List.flatten (congrArg List.ofFn ?_))) rfl
  exact funext (bit_fields p f i)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
