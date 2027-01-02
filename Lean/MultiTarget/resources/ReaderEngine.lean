import ReaderControl
import ReaderArguments
import ReaderData
import PulseLookup
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
variable {u c : ℕ} [NeZero u]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

/-! Factor the unrestricted reader obligation into the two sources of
local gates. One device reader takes three arguments, and one unguarded
leaf reader takes a single argument. The control expansion, inverse,
concatenation, stack management and serialization are constructed here. -/
namespace Dynamic
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

inductive Task where
  | boot | pre | post | probe | finalTest

def request (m : Task) (r : List ℕ) : Request :=
  let j := atReg 0 r
  let i := atReg 1 r
  let l := atReg 2 r
  match m with
  | .boot => .step .boot i j
  | .pre => .step (.pre l) i j
  | .post => .step (.post l) i j
  | .probe => .test (some l)
  | .finalTest => .test none

abbrev width (n : ℕ) := MatrixOracle.slots p +
  innerWidth p (W n) (a.uniform.time n) ((full p).room a sz n)

def device (m : Task) (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ) :
    Pad p (width a sz n+1) :=
  match request m r with
  | .step A t j => mask v (Source.Adaptive.Readout.output a n v.1.keys) A t
      (chooseAt p (W n) (U n) (a.uniform.time n) j)
      (output_le a n v.1.keys) ((full p).enough a sz n)
  | .test i => readAt a sz (fun _ => i) n v []

def leaf (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ) :
    List (Local (Header p) (width a sz n+1)) :=
  words v ((full p).gatesAt a sz n v)
    (chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r))

def deviceFields (m : Task) (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ) :=
  (device a sz m n v r).map (fields (w:=(full p).wires a sz n))

structure Kernels where
  deviceReader : ∀ m, Indexed (packetInput p U C true) 3 (missing p) (deviceFields a sz m)
  leafReader : Indexed (packetInput p U C true) 1 (missing p)
    (fun n x r => (leaf a sz n x r).map fields)

def signal : Counter (packetInput p U C true) d (fun n _ _ => width a sz n+1) :=
  (Counter.unary (signalGen a sz (full p).bits) 1).congr (fun _ _ _ _ => one_mul _)

variable (b : Kernels a sz)

def stepReader {d : ℕ} {f : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ} (m : Task) (A : List ℕ → Pass) (l : Counter (packetInput p U C true) d f)
    (hd : 3 < d)
    (ok : ∀ n (x : Packet p (U n) (C n)) r,
      request m [atReg 1 r,atReg 3 r,f n x r] =
        .step (A (r.drop 2)) (atReg 3 r) (atReg 1 r)) :
    FieldAccess a sz d (partAt a sz A) :=
  let select : Counter (packetInput p U C true) d (fun _ _ r => atReg 1 r) :=
    Counter.reg ⟨1,by omega⟩
  let t : Counter (packetInput p U C true) d (fun _ _ r => atReg 3 r) := Counter.reg ⟨3,hd⟩
  let tests := fun n x r => device a sz m n x [atReg 1 r,atReg 3 r,f n x r]
  let body := fun n x r => leaf a sz n x [atReg 1 r]
  let raw := replay (tests:=tests) (body:=body) (f:=width a sz) (signal a sz)
    ((b.deviceReader m).invoke3 select t l) (b.leafReader.invoke select)
  toLines _ (raw.congr (by
    intro n x r _
    simp only [tests,device,ok]
    rfl))

def testReader {d : ℕ} {f : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ} (m : Task) (A : List ℕ → Option ℕ)
    (l : Counter (packetInput p U C true) d f)
    (ok : ∀ n (x : Packet p (U n) (C n)) r, request m [0,0,f n x r] = .test (A r)) :
    FieldAccess a sz d (readAt a sz A) :=
  toLines _ (((b.deviceReader m).invoke3 (Counter.const 0) (Counter.const 0) l).congr (by
    intro n x r _
    simp only [deviceFields,device,ok]
    rfl))

def build : Indexing a sz where
  boot := stepReader a sz b .boot _ (Counter.const 0) (by decide) (by intros; rfl)
  pre := stepReader a sz b .pre _ (Counter.reg ⟨5,by decide⟩) (by decide) (by
    intros; simp [request,atReg,List.getElem?_drop])
  post := stepReader a sz b .post _ (Counter.reg ⟨5,by decide⟩) (by decide) (by
    intros; simp [request,atReg,List.getElem?_drop])
  probe := testReader a sz b .probe _ (Counter.reg ⟨1,by decide⟩) (by intros; rfl)
  finalTest := testReader a sz b .finalTest _ (Counter.const 0) (by intros; rfl)

def compiled := physicalSchedule a sz (build a sz b)

theorem preservation {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Corresponds a (compiled a sz b) base i) ∧
    (Poly (MatrixOracle.time sz a (compiled a sz b) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (compiled a sz b) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (compiled a sz b) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (compiled a sz b) (amplify a))) :=
  indexed_preservation a sz (build a sz b) base

end Dynamic

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
