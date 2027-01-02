import BitShortRowsClock

/-! The clocked binary printer reconstructs a boot program with one
digest slice per input key. Empty banks and duplicate keys need no
special precondition. Each user costs two hash calls. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p) (w : ℕ)

theorem compiled (t : ℕ) :
    let s := parse (Rows.slots p u+w) (Rows.tape keys w)
    (s.compile t).program.leaves = u*(field p+8)+7 ∧
    (s.compile t).program.calls = 2*u := by
  dsimp only [Rows.tape,StructPort.stream]
  rw [Assembler.parse_emit,Program.leaves,Script.compile_cost,Program.weighted_calls,
    Script.compile_cost]
  change (block (Rows.code keys w)).leaves + 2*(0+1)+(2*0+4)*1 = _ ∧
    (block (Rows.code keys w)).weighted 1 0 0 + 2*(0+0)+(2*0+4)*0 = _
  rw [block_size,Rows.size,← Program.weighted_calls,Rows.calls]
  exact ⟨rfl,rfl⟩

variable (plus : Bool) (n : ℕ) {c : ℕ} (cache : Bool) (z : Packet p (users plus n) c)

theorem checked (d : ℕ) (h : PrivateCoins.Tape p) (T : Table p) :
    let u := users plus n
    let bs := output plus n cache z
    match (decode p u w bs).1 with
    | none => False
    | some gs =>
      prepared (Assembly.gate h T (block gs)) (initial p (Rows.slots p u+w+1)) =
        Loader.vector (view p (Rows.slots p u) w (bank z.1.keys h T,initial p (w+1))) ∧
      (∀ i, BitRecord.Reply.Digest.read (bank z.1.keys h T) i = h (.inl (z.1.keys i))) ∧
      gs.length = unaryValue (instructionGen p plus 0) n ∧
      (block gs).leaves = unaryValue (instructionGen p plus 1) n ∧
      (block gs).calls = 2*u ∧
      blockPhysical d gs ≤ u * (field p + (2*localRate (portWidth p)+4) +
        2*queryWork d (Figure5LimitedEncoding.bits p)) + 1 := by
  rw [printed]
  dsimp only
  rw [roundtrip]
  simp only [unaryValue_eq]
  exact ⟨(Rows.loaded z.1.keys h T w).start,read_bank _ _ _,Rows.size _ _,
    (block_size _).trans (congrArg (·+1) (Rows.size _ _)),Rows.calls _ _,Rows.price _ _ _⟩

/-- Both the expanded cursor tape and the direct decoder yield the
same prepared state as the loader that merges equal key requests.
The instruction clock for the complete monitor charges the final boot
identity, two empty tail blocks, and four monitor leaves. -/
theorem checked_script (t : ℕ) (h : PrivateCoins.Tape p) (T : Table p) :
    let u := users plus n
    let bs := output plus n cache z
    let d := parse (Rows.slots p u+w) (Demand.tokens (pick z.1.keys) w)
    match script p u w bs with
    | none => False
    | some s =>
      prepared (Assembly.gate h T s.boot) s.initial =
        prepared (Assembly.gate h T d.boot) d.initial ∧
      (s.compile t).program.leaves = unaryValue (instructionGen p plus 7) n ∧
      (s.compile t).program.calls = 2*u := by
  rw [printed]
  dsimp only
  rw [script_eq]
  simp only [unaryValue_eq]
  exact ⟨Rows.equivalent z.1.keys h T w,compiled z.1.keys w t⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
