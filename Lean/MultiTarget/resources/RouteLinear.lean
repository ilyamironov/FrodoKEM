import RouteExample

/-! Exact output length on the growing empty program. The emitted tape
grows by six tokens per additional spectator wire. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Example
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit SparseDB QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private Physical.ANDNOT from PhysDecision

theorem empty_length {p : Profile} {u c : ℕ → ℕ} (sz : Sizes u c) (n : ℕ)
    (z : MatrixOracle.Packet p (u n) (c n)) :
    (((idle p u).schedule sz).words n z).length =
      6*n + (23 + 5*Physical.wires p 0 1 + 3*Source.Translate.spill p) := by
  have eq := (idle p u).emitted sz n z
  change Physical.compile n 1 ([] : List (Source.Opcode p)) = some _ at eq
  change some (Physical.assemble p 1 (([] : List (Source.Translate.Command n)),0)) = _ at eq
  rw [← Option.some.inj eq]
  simp only [Physical.assemble,Physical.listing,Physical.wires,Physical.size,
    Physical.decision,Physical.ANDNOT,Assembler.emit,Assembler.segments,Assembler.segment,
    Assembler.ins,Assembler.instruction,Assembler.issue,Assembler.move,
    List.map_nil,List.replicate_succ,List.replicate_zero,List.flatMap_nil,List.flatMap_cons,
    List.length_append,List.length_cons,List.length_nil,List.length_replicate,
    Fin.val_last,Fin.val_zero,Fin.val_natAdd,Fin.val_castAdd,
    Physical.extra,Physical.tableWidth,Nat.zero_mul,Source.Translate.width]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Example
