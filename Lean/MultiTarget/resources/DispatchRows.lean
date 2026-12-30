import Dispatch

/-! The compiled schedule realizes the merged operations on arbitrary
superpositions, including entanglement with a recorded history.
Correctness on a restricted subspace can be established slice by slice. -/
namespace Frodo.Security.SeedOnly.PrivateCoins.Dispatch
open Frodo Figure5Expansion QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open Control
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500
set_option linter.unusedSectionVars false

variable {p : Profile} {Y I K J M H : Type} [Fintype Y] [Fintype I] [Fintype K]
    {w q k : ℕ} {msg : H → J → M} (d : Dispatch p Y K w)
    (code : Y ↪ (Fin w → Bool)) (h : Tape p) (T : Table p)

def liftRows (pack : State I → State K) (v : State (Y × I)) : State (Y × K) :=
  WithLp.toLp 2 fun z => pack (row v z.1) z.2

theorem row_lift (pack : State I → State K) (v : State (Y × I)) (y : Y) :
    row (liftRows pack v) y = pack (row v y) := rfl

theorem keep_union (E : Y → Finset I) (v : State (Y × I)) (y : Y) :
    row (keep (unionEvent E) v) y = keep (E y) (row v y) := by
  ext i
  simp [keep,unionEvent,row]

theorem run_packed (pack : State I → State K) (U : Y → Unitary I)
    (ok : Y → State I → Prop)
    (step : ∀ y ψ, ok y ψ → ((d.atBits (code y)).lower h).run T (pack ψ) = pack (U y ψ))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    ((d.compile code).lower h).run T (liftRows pack v) = liftRows pack (act U v) := by
  ext ⟨y,z⟩
  change row _ y z = row (liftRows pack (act U v)) y z
  rw [row_run,row_lift,row_lift,row_act,step _ _ (hv y)]

theorem keep_packed (pack : State I → State K)
    (E : Y → Finset I) (ready : Finset K) (ok : Y → State I → Prop)
    (step : ∀ y ψ, ok y ψ →
      keep ready (((d.atBits (code y)).lower h).run T (pack ψ)) =
        ((d.atBits (code y)).lower h).run T (pack (keep (E y) ψ)))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    keep (unionEvent fun _ : Y => ready) (((d.compile code).lower h).run T (liftRows pack v)) =
      ((d.compile code).lower h).run T (liftRows pack (keep (unionEvent E) v)) := by
  ext ⟨y,z⟩
  change row (keep _ _) y z = row (((d.compile code).lower h).run T _) y z
  rw [keep_union,row_run,row_run,row_lift,row_lift,keep_union,step _ _ (hv y)]

variable (pack : State I → State K) (ok : Y → State I → Prop)
    (a : Y → Line I J M H msg k) (s : Y → Script I J M H msg q k)

theorem line_prepare
    (step : ∀ y ψ, ok y ψ →
      ((d.atBits (code y)).lower h).run T (pack ψ) = pack ((a y).probe.prepare ψ))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    ((d.compile code).lower h).run T (liftRows pack v) =
      liftRows pack ((Line.merge a).probe.prepare v) :=
  run_packed d code h T pack (fun y => (a y).probe.prepare) ok step v hv

theorem line_reference
    (step : ∀ y ψ, ok y ψ →
      ((d.atBits (code y)).lower h).run T (pack ψ) = pack ((a y).probe.reference ψ))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    ((d.compile code).lower h).run T (liftRows pack v) =
      liftRows pack ((Line.merge a).probe.reference v) :=
  run_packed d code h T pack (fun y => (a y).probe.reference) ok step v hv

theorem marked_union (m : J → M) :
    ((Line.merge a).probe.layer m).marked =
      unionEvent (fun y => ((a y).probe.layer m).marked) := by
  ext ⟨y,i⟩
  simp [unionEvent, Line.merge, Line.mergedProbe, Probe.layer]

theorem keep_merged (m : J → M) (ready : Finset K)
    (step : ∀ y ψ, ok y ψ →
      keep ready (((d.atBits (code y)).lower h).run T (pack ψ)) =
        ((d.atBits (code y)).lower h).run T (pack (keep ((a y).probe.layer m).marked ψ)))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    keep (unionEvent fun _ : Y => ready) (((d.compile code).lower h).run T (liftRows pack v)) =
      ((d.compile code).lower h).run T
        (liftRows pack (keep ((Line.merge a).probe.layer m).marked v)) := by
  rw [marked_union]
  exact keep_packed d code h T pack (fun y => ((a y).probe.layer m).marked) ready ok step v hv

theorem script_first
    (step : ∀ y ψ, ok y ψ →
      ((d.atBits (code y)).lower h).run T (pack ψ) = pack ((s y).first ψ))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    ((d.compile code).lower h).run T (liftRows pack v) =
      liftRows pack ((Script.merge s).first v) :=
  run_packed d code h T pack (fun y => (s y).first) ok step v hv

theorem script_event (ready : Finset K)
    (step : ∀ y ψ, ok y ψ →
      keep ready (((d.atBits (code y)).lower h).run T (pack ψ)) =
        ((d.atBits (code y)).lower h).run T (pack (keep (s y).event ψ)))
    (v : State (Y × I)) (hv : ∀ y, ok y (row v y)) :
    keep (unionEvent fun _ : Y => ready) (((d.compile code).lower h).run T (liftRows pack v)) =
      ((d.compile code).lower h).run T (liftRows pack (keep (Script.merge s).event v)) :=
  keep_packed d code h T pack (fun y => (s y).event) ready ok step v hv

end
end Frodo.Security.SeedOnly.PrivateCoins.Dispatch
