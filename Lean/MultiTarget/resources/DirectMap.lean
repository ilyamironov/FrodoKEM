import DirectBoard
import DirectSource
import PhysLayoutCost

/-! A layout for every logical column. Its inactive part uses the standard
sparse encoding and a disjoint tag. The last wire stays zero on both parts.
There are no event-dependent gates or queries in this construction. -/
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
abbrev room (p : Profile) (w d q : ℕ) :=
  Physical.allocated p w (addressWidth p) (2*q) d 0

abbrev wires (p : Profile) (w d q : ℕ) := last p w d (room p w d q)

def raw (p : Profile) [LinearOrder (Derive p)] (w d q : ℕ) :
    Layout (Physical.cost p w d) (2*q) (Register p (room p w d q)) :=
  Physical.layout (canonical p) (2*q) d 0 (Classical.arbitrary (Field p))
    (Physical.emptyEntry p w) le_rfl

def carrier (E : Finset (Label p w d)) (q : ℕ) :
    Carrier (LogBits d × Wires p w) (Label p w d) (Register p (wires p w d q+1))
      (Physical.cost p w d) (2*q) where
  ref := records (first (Classical.arbitrary (Field p)) w) (observation p w) d
  live := Board.live p w d (room p w d q)
  other x := spare p w d (decide (x ∈ E)) ((raw p w d q).label x)
  disjoint x _ := separated x _ _
  faithful i j hi hj eq := (raw p w d q).faithful i j hi hj (spare_inj p w d _ _ _ _ eq)

def layout (E : Finset (Label p w d)) (q : ℕ) :
    Layout (Physical.cost p w d) (2*q) (Register p (wires p w d q+1)) :=
  ⟨(carrier E q).label,(carrier E q).inject⟩

theorem idle (E : Finset (Label p w d)) (q : ℕ) (x : Label p w d) :
    ((layout E q).label x).2 (Fin.last _) = false := by
  let C := carrier E q
  change (C.label x).2 _ = _
  by_cases h : ∃ z, C.ref z = x
  · obtain ⟨z,rfl⟩ := h
    rw [Carrier.on]
    exact off _ _
  · rw [Carrier.off C x h]
    exact spare_off _ _ _ _

theorem event (E : Finset (Label p w d)) (q : ℕ) (i : Fin (w+1))
    (ok : ∀ h x, recordLabel (first (Classical.arbitrary (Field p)) w)
      (observation p w) d h x ∈ E ↔ Flow.read i x = true)
    (x : Label p w d) :
    ((layout E q).label x).2 (data p (d+(1+room p w d q)+1) i) = true ↔ x ∈ E := by
  refine (carrier E q).test (fun x => x ∈ E)
    (fun z => z.2 (data p (d+(1+room p w d q)+1) i) = true) ?_ ?_ x
  · intro z
    exact (congrArg (· = true) (signal z i _)).to_iff.trans (ok z.1 z.2).symm
  · intro y
    simp only [carrier,spare_signal,decide_eq_true_eq]

end Board

section
variable {I J M : Type} [Fintype I] {wt : I → ℕ}
  (e : Layout wt d (Register p (n+1))) (h : PrivateCoins.Tape p) (T : Table p) (m : J → M)
  (i : Fin (n+1)) (off : ∀ x, (e.label x).2 i = false)

include off in
theorem pads (xs : Fin q → Rewind.Probe I J M) (sil : ∀ j, Inactive (xs j)) :
    List.Forall₂ (BasisMatches e h T m) (List.ofFn xs)
      ((List.replicate q (⟨[],[],[],i⟩ : Segment p (n+1))).map Assembler.cell) := by
  induction q with
  | zero => rw [List.ofFn_zero,List.replicate_zero,List.map_nil]; exact .nil
  | succ q ih =>
    rw [List.ofFn_succ,List.replicate_succ,List.map_cons]
    refine .cons ⟨PhysColumns.direct e h T (sil 0).1,PhysColumns.direct e h T (sil 0).2.1,
      PhysColumns.literal e h T i ?_⟩ (ih _ (fun j => sil j.succ))
    intro x _
    simp [off,Probe.layer,(sil 0).2.2]

end
end
end Frodo.Security.SeedOnly.UniformGate.Direct
