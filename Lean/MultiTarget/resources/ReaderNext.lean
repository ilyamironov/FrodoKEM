import ReaderNextTest

/-! Uniform reader for any destination, key and time of a pulse layer.
All source and branch ordinals remain unbounded tape counters. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ}

namespace Next

def operands (p : Profile) (w u c k : ℕ) :=
  args (w+1) u (keyTarget p w u c k) (keyLeft p w u c k)
    (keyRight p w u c k) (keyUser p w u c k)

def output (op : Source.Opcode p) (w u c q branch dst key time : ℕ) :=
  let b := 4*q
  let v := phaseNum b time
  let i := remaining b time
  let selected := chooseAt p w u q branch
  test (operands p w u c key) b v i (record b time) dst
    ((Radix.code p w u).number (selected.map Prod.fst))
    ((selected.map (fun x => x.2.val)).getD 0)
    (predicate p w u q branch none)
    (dispatch (markers b v) (cap 4 i) (keyFixed p c key) op)

theorem output_eq (op : Source.Opcode p) {w u c q : ℕ} (branch : ℕ)
    (j : Option (Pulse.Time (4*q))) (z : Key p w u c) (t : Pulse.Time (4*q)) :
    output op w u c q branch (Rank.position j) (Rank.position z) (Rank.position t) =
      Pulse.next (predicate p w u q branch) op z t j := by
  obtain ⟨v,i,r⟩ := clockParts t
  have hm : markers (4*q) (Rank.position t.1) = mark (Pulse.phase t.1) := mark_eq _
  simp only [output,operands,v,i,r,keyTarget_eq,keyLeft_eq,keyRight_eq,keyUser_eq,keyFixed_eq,
    hm]
  rw [test_eq,dispatch_eq]
  unfold Pulse.next
  rcases Pulse.pulse (Pulse.phase t.1) t.2.1.val op z with _|⟨_,_,_⟩ <;> rfl

variable (a : Source.Family p U W) (sz : Sizes U C)
    {d : ℕ} {branch dst key time : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def readOperands (K : Counter (packetInput p U C true) d key) :
    ∀ v, Counter (packetInput p U C true) d
      (fun n x r => operands p (W n) (U n) (C n) (key n x r) v)
  | .span => span a d
  | .users => users sz d p
  | .target => readTarget a sz K
  | .left => readLeft a sz K
  | .right => readRight a sz K
  | .user => readUser a sz K

def readOutput (op : Source.Opcode p)
    (J : Counter (packetInput p U C true) d branch)
    (D : Counter (packetInput p U C true) d dst)
    (K : Counter (packetInput p U C true) d key)
    (T : Counter (packetInput p U C true) d time) :
    Read (packetInput p U C true) d (fun n x r =>
      output op (W n) (U n) (C n) (a.uniform.time n) (branch n x r)
        (dst n x r) (key n x r) (time n x r)) := by
  let b := ticks (C:=C) a d
  let v := readPhase b T
  let i := readRemaining b T
  let r := readRecord b T
  let which := (readMarkers b v).pair ((Read.truncate 4 i).pair (readFixed a sz K))
  let code := (instructionNumber a sz J).counter
  let slot := recordNumber a sz J
  let off := absence a sz J
  exact which.branchRead
    (body:=fun z n x l => test (operands p (W n) (U n) (C n) (key n x l))
      (4*a.uniform.time n) (phaseNum (4*a.uniform.time n) (time n x l))
      (remaining (4*a.uniform.time n) (time n x l)) (record (4*a.uniform.time n) (time n x l))
      (dst n x l) ((Radix.code p (W n) (U n)).number
        ((chooseAt p (W n) (U n) (a.uniform.time n) (branch n x l)).map Prod.fst))
      (((chooseAt p (W n) (U n) (a.uniform.time n) (branch n x l)).map (fun y : Pulse.Code p (W n) (U n) × Fin (4*a.uniform.time n+1) => y.2.val)).getD 0)
      (predicate p (W n) (U n) (a.uniform.time n) (branch n x l) none) (dispatch z.1 z.2.1 z.2.2 op))
    (fun z => readTest (x:=fun n x l => operands p (W n) (U n) (C n) (key n x l))
      (readOperands a sz K) b v i r D code slot off (dispatch z.1 z.2.1 z.2.2 op))

end Next

def nextAt (a : Source.Family p U W) (sz : Sizes U C) (op : Source.Opcode p) :
    NextReader a C op := by
  intro d branch dst key time J D K T
  refine ⟨_,Next.readOutput a sz op J D K T,?_⟩
  intro n x r j z t hj hz ht
  rw [hj,hz,ht]
  exact Next.output_eq op _ j z t

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
