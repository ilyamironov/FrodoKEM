import DirectEventCorrect
import QAdaptive
import DirectEventStage
import DirectEventFinal

/-! Equivalence with the actual script readouts on every history, including
unreachable histories and truncated traces. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (m : Slot u c → Field p) (b : Field p)

variable [NeZero u]
open NormalForm.BitCircuit

def network (u c n : ℕ) [NeZero u] (e : Physical.Entry p w) (i : Option ℕ)
    (ops : List (Opcode p)) : Net (Input p w u c n) Unit :=
  .seq (.layer (prepare e i)) (detector w u c ops)

def read (e : Physical.Entry p w) (i : Option ℕ) (ops : List (Opcode p))
    (x : Physical.Label p w n) : Bool :=
  (network u c n e i ops).eval (packed (original V m b x) e x) ()

def source (u c : ℕ) [NeZero u] (T : Table p) (g : G₁ p) (ops : List (Opcode p))
    (w : ℕ) : Target p w u c :=
  execute T g (compile w u ops) (bits (start p w u)) Hist.empty

variable (T : Table p) (g : G₁ p) (ops : List (Opcode p))

theorem read_ok (e : Physical.Entry p w) (i : Option ℕ) (x : Physical.Label p w n) :
    read V m b e i ops x = true ↔ reference V m b (source u c T g ops w) [] i x := by
  rw [read,network,Net.eval,Net.eval,prepare_eval,detector_eval]
  change result V m b x (replay V ops (.inl (start p w u,headOf V Hist.empty [] i x))) =
    true ↔ _
  rw [replay_eq]
  exact scan_ok V m b T g _ _ _ _ _ _

theorem readouts (e : Physical.Entry p w) (x : Physical.Label p w n) {q k : ℕ}
    (fit : ((Transport.realize V (source u c T g ops w) []).lower b).Fits n q k) :
    let S := Control.build e _ n q k fit
    (read V m b e none ops x = true ↔ x ∈ S.event) ∧
      ∀ j : Fin q, (read V m b e (some j.val) ops x = true ↔
        ∃ a ∈ (S.body j).probe.candidates x, m a.1 = a.2) := by
  have eq := Control.Structural.readouts m e _ fit x
  exact ⟨(read_ok V m b T g ops e none x).trans eq.1.symm,
    fun j => (read_ok V m b T g ops e _ x).trans (eq.2 j).symm⟩

variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (pubs : Fin (users l) → Pub p)

def output := (a.uniform.machine.run l (sourceInput pubs) (unaryValue a.boundGen l)).output

omit [LinearOrder (Derive p)] in
theorem output_le : (output a l pubs).length ≤ a.uniform.time l := by
  rw [output,(a.generated l pubs).2]
  exact a.uniform.length l pubs

theorem generated_ok (V' : View p (users l) c) (m' : Slot (users l) c → Field p)
    (e : Physical.Entry p (work l)) (i : Option ℕ) (x : Physical.Label p (work l) n) :
    read V' m' b e i (output a l pubs) x = true ↔
      Control.Structural.test m' ((Transport.realize V'
        (Wire.emit g (Parallel.compile ((a.strategy l T).play pubs)) Hist.empty) []).lower b) n i x := by
  rw [← generated]
  exact read_ok V' m' b T g _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
