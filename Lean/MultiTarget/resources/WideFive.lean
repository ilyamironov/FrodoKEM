import WideAux
import WideOrder
import WideLines

/-! All five original indexed readers feed a common translating printer.
No indexed access hypothesis remains in the public theorem. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

open MatrixOracle.Detect
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (ins literal)
open Routed (ScriptAt)

def steps {d : ℕ} (A : List ℕ → Pass)
    (gen : FieldAccess a sz (d+2) (partAt a sz A)) :
    ScriptAt p U C d (fun i v ctx => ins (emit ((full p).steps a sz i v (A ctx) (atReg 1 ctx)))) :=
  (indexedLoop (ordinalGen a sz)
    (fun i v ctx => part a sz i v (A ctx) (atReg 1 ctx)) _
    (Template.printLines (widthGen a sz (full p).bits) gen)
    (fun _ _ _ _ _ => rfl)).congr (fun i v _ _ => (portions a sz i v _ _).symm)

def detector {d : ℕ} (probe : List ℕ → Option ℕ)
    (gen : FieldAccess a sz d (readAt a sz probe)) :
    ScriptAt p U C d (fun i v ctx => ins (emit (((full p).blocks a sz i v).read (probe ctx)))) :=
  (Template.printLines (widthGen a sz (full p).bits) gen).congr
    (fun i v ctx _ => congrArg (fun xs => ins (emit xs)) (readAt_eq a sz probe i v ctx))

def indexed : Routed.IndexedBlocks (blocks a sz) where
  start := initialScript a sz
  boot := steps a sz (fun _ => .boot) (Focus.readers a sz).boot
  pre := steps a sz (fun r => .pre (atReg 3 r)) (Focus.readers a sz).pre
  post := steps a sz (fun r => .post (atReg 3 r)) (Focus.readers a sz).post
  test := detector a sz _ (Focus.readers a sz).probe
  tail := detector a sz _ (Focus.readers a sz).finalTest
  probeMove := signal a sz (fun ctx => some (atReg 1 ctx))
  finalMove := signal a sz (fun _ => none)

def printer : Routed.Printer a (blocks a sz) := (indexed a sz).printer a (sizeGen a sz)

def monitor := Routed.schedule a (blocks a sz) (printer a sz)

theorem generates (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    let f := monitor a sz
    let pkt := (v,MatrixOracle.registered A v.keys)
    f.uniform.machine.emits i (serial true pkt) (f.uniform.time i) (Routed.words a (blocks a sz) i pkt) ∧
      f.build i A v = parseAt a sz i A v := by
  intro f pkt
  refine ⟨f.uniform.generates i pkt,?_⟩
  rw [MatrixOracle.Schedule.build_eq]
  rfl

theorem preservation {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Corresponds a (monitor a sz) base i) ∧
    (Poly (MatrixOracle.time sz a (monitor a sz) (fun _ => 0)) ∧
     Poly (MatrixOracle.space sz a (monitor a sz) (fun _ => 0))) ∧
    (Poly (MatrixOracle.time sz a (monitor a sz) (amplify a)) ∧
     Poly (MatrixOracle.space sz a (monitor a sz) (amplify a))) :=
  Routed.preservation a _ base sz (printer a sz) (checked a sz base)


end
end Frodo.Security.SeedOnly.UniformGate.Wide
