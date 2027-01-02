import PublicLower
import QAssembler
namespace Frodo.Security.SeedOnly.UniformGate.Free.Lower
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Physical.HeaderGate
open Frodo.KEM (Profile)
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I : Type} [Fintype I] {w : ℕ}

structure Backend (p : Profile) (I : Type) [Fintype I] (w : ℕ) where
  embed : I ↪ Register p (w+1)
  gates : Program p I → List (Op p (w+1))
  signal : Finset I → Fin (w+1)

namespace Backend
variable (b : Backend p I w)

def segment (c : Assembly.Cell p I) : Segment p (w+1) :=
  ⟨code b.gates c.before,code b.gates c.test,code b.gates c.oracle,b.signal c.ready⟩

def listing (s : Assembly.Script p I) : Assembler.Listing p w :=
  ⟨code b.gates s.boot,s.cells.map b.segment,code b.gates s.decide,b.signal s.event⟩

def flag (s : Finset I) : Prop :=
  ∀ i, (b.embed i).2 (b.signal s) = true ↔ i ∈ s

structure CellOK (c : Assembly.Cell p I) : Prop where
  before : Ready b.embed b.gates c.before
  test : Ready b.embed b.gates c.test
  oracle : Ready b.embed b.gates c.oracle
  signal : b.flag c.ready

structure Valid (s : Assembly.Script p I) : Prop where
  start : initial p (w+1) = b.embed s.initial
  boot : Ready b.embed b.gates s.boot
  cells : ∀ c ∈ s.cells, b.CellOK c
  decide : Ready b.embed b.gates s.decide
  event : b.flag s.event

open SynthTransport (CellAlong Rel)
variable (h : Tape p) (T : Table p)
theorem probes (cs : List (Assembly.Cell p I)) (hs : ∀ c ∈ cs, b.CellOK c) :
    List.Forall₂ (CellAlong h T b.embed) cs ((cs.map b.segment).map Assembler.cell) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    have ok := hs c (List.mem_cons_self ..)
    refine .cons ⟨correct _ _ _ ok.before h T,correct _ _ _ ok.test h T,
      correct _ _ _ ok.oracle h T,fun i => ?_⟩ (ih fun c hc => hs c (List.mem_cons_of_mem _ hc))
    exact (probeBit_mem (p:=p) _ (b.embed i)).trans (ok.signal i)

theorem parsed (s : Assembly.Script p I) (ok : b.Valid s) :
    Rel h T b.embed s (parse w (Assembler.emit (b.listing s))) := by
  rw [Assembler.parse_emit]
  exact ⟨ok.start,correct _ _ _ ok.boot h T,b.probes h T _ ok.cells,
    correct _ _ _ ok.decide h T,fun i => (probeBit_mem (p:=p) _ (b.embed i)).trans (ok.event i)⟩

end Backend
end
end Frodo.Security.SeedOnly.UniformGate.Free.Lower
