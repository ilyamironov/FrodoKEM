import StructControlTape
import QCursorTape
import MatHeaderProgram

/-! Translate each frame/work gate to actual local gates before adding
cursor controls. In particular reads and transpositions include the spill. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}

open Source Source.Adaptive Source.Adaptive.Compact
open Physical.HeaderGate


def cmd : Local (Frame p) (w+1) → Cmd p w
  | .x i => .basic (.action (.flip i))
  | .cx a i => .basic (.action (.cx a i))
  | .ccx a b i => .basic (.action (.ccx a b i))
  | .had i => .basic (.action (.had i))
  | .t i => .basic (.action (.t i))
  | .tdg i => .basic (.action (.tdg i))
  | .read v i => .read v i
  | .swap v t i => .swap v t i

def base (j : Scratch (Translate.spill p) k) (g : Local (Frame p) (w+1)) :
    List (Local (Header p) (Translate.width p w+k)) :=
  (HeaderGate.lower j (cmd g)).filterMap fun op => match op with
    | .localGate x => some x
    | _ => none

theorem base_eq (j : Scratch (Translate.spill p) k) (g : Local (Frame p) (w+1)) :
    (base j g).map Op.localGate = HeaderGate.lower j (cmd g) := by
  cases g <;> try rfl
  all_goals simp [base,cmd,HeaderGate.lower,HeaderGate.physical,Function.comp_def]

theorem len_base (j : Scratch (Translate.spill p) k) (g : Local (Frame p) (w+1)) :
    (base j g).length ≤ 17 * Translate.spill p + 15 := by
  have := lower_size j (cmd g)
  rw [←base_eq,List.length_map] at this
  exact this

theorem base_ok (h : PrivateCoins.Tape p) (T : Table p) (j : Scratch (Translate.spill p) k)
    (r : Bits k) (free : clean j r) (g : Local (Frame p) (w+1)) :
    Along (route r) (localGate g) (chain (base j g)) := by
  have z := lower_ok j h T r free (cmd g)
  have he : meaning T (cmd g) = localGate g := by cases g <;> rfl
  rw [he,←base_eq] at z
  intro s t eq x
  rw [←block_eq h T]
  exact z s t eq x

/-- Suffix wires are indexed by the very same socket pins as a compact
cursor update. This can be placed next to any additional spectator bank. -/
structure Bank (p : Profile) (w u k : ℕ) where
  pin : Socket p w u ↪ Fin k
  aux : Scratch (Translate.spill p) k

def Bank.live (d : Bank p w u k) (q : Socket p w u) :=
  Fin.natAdd (Translate.width p w) (d.pin q)

structure Ready (d : Bank p w u k) (r : Cursors p w u) (v : Bits k) : Prop where
  free : clean d.aux v
  drives : ∀ i b, v (d.pin (.live i,b)) = (bits r i ^^ b)
  high : v (d.pin (.zero,true)) = true

theorem Ready.lookup {d : Bank p w u k} {r : Cursors p w u} {v : Bits k}
    (h : Ready d r v) (i : Bit p w u) (b : Bool) (x : Wires p w) :
    (route v x).2 (d.live (.live i,b)) = (bits r i ^^ b) :=
  (Suffix.high _ _ _).trans (h.drives i b)

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
