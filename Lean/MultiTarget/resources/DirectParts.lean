import DirectMap

/-! Identification of the emitted boot state, padded probe sequence and output bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open Physical RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
open Games QuantumDecapInstrument.Sequence Wire
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open SparseDB

namespace Board
variable {J H : Type} (msg : H → J → Field p)
  (h : PrivateCoins.Tape p) (T : Table p) (m : J → Field p) (a : Flow w)
  (t : PlanTree p w msg)
  (ok : Matches (first (Classical.arbitrary (Field p)) w) (observation p w)
    (fun x => Flow.read a.output x) (t.lower (Classical.arbitrary (Field p))) (a.paths T))
  (quiet : Quiet (t.lower (Classical.arbitrary (Field p))))

include ok quiet in
theorem parts (fit : t.Fits a.count q k) (unit : ‖Physical.init p w‖ = 1) :
    BasisParts (layout (Branch.compile t fit (Physical.init p w) unit).plan.event q) h T m
      (Branch.compile t fit (Physical.init p w) unit).plan
      (parse _ (Assembler.emit (listing p q (room p w a.count q) a))) := by
  rw [Assembler.parse_emit]
  let P := (Branch.compile t fit (Physical.init p w) unit).plan
  let z := Physical.emptyEntry p w
  let fit' := t.lower_fits (Classical.arbitrary (Field p)) fit
  let C := carrier P.event q
  constructor
  · let v := prepared (Assembly.gate h T (block (listing p q (room p w a.count q) a).boot))
      (initial p _)
    let s := (a.paths T).vector (src p w)
    have eq := Prep.branch_input t fit (Physical.init p w) unit
    have coord (x : LogBits a.count × Wires p w) : P.input (C.ref x) = s x := by
      rw [show P.input = _ from eq]
      refine ok.beginAt fit' z (src p w)
        (Branch.put (Classical.arbitrary (Field p)) (Physical.init p w)) ?_ x.1 x.2
      intro i
      change Branch.put (Classical.arbitrary (Field p)) (Physical.init p w)
        (Classical.arbitrary (Field p),i,fun _ => none) = src p w i
      simp [Physical.init,Branch.put,emptyInit,src]
    have nu : ‖P.input‖ = ‖s‖ := by
      rw [show P.input = _ from eq,Prep.first,LinearIsometryEquiv.norm_map,
        Control.blank_norm,Branch.put_norm,unit]
      simp [s,Paths.norm_vector,src]
    have nv : ‖v‖ = ‖s‖ := by
      simp [v,Suffix.prep,s,Paths.norm_vector,src]
    ext y
    exact C.transfer s P.input v coord (boot h T q _ a) nu nv y
  · exact pads (layout P.event q) h T m (Fin.last _) (idle P.event q)
      (fun i => ((Control.build z _ _ _ _ fit').body i).probe)
      (inactive _ quiet z fit')
  · exact PhysColumns.literal (layout P.event q) h T _
      (fun y _ => event P.event q a.output (ok.event fit' z) y)

include ok quiet in
theorem parts_of_flow (r : ℕ) (hr : r = a.count)
    (fit : t.Fits r q k) (unit : ‖Physical.init p w‖ = 1) :
    ∃ e : Layout (Physical.cost p w r) (2*q) (Register p (wires p w a.count q + 1)),
      BasisParts e h T m (Branch.compile t fit (Physical.init p w) unit).plan
        (parse _ (Assembler.emit (listing p q (room p w a.count q) a))) := by
  subst r
  exact ⟨_,parts msg h T m a t ok quiet fit unit⟩

end Board
end
end Frodo.Security.SeedOnly.UniformGate.Direct
