import PhysLinear

/-! # Emitting a decoded source transcript

Only work gates remain after a successful linear decode. Emission adds
no history records and realization leaves the seed database untouched. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source QuantumChallengeCell
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 130000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false in
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}

def finish (p : Profile) (i : Fin (w+1)) :=
  Finset.univ.filter fun z : Source.Wires p w => z.2.2.2 i

variable (T : Table p) (i : Fin (w+1)) (xs : List (Translate.Command w))
  (g : G₁ p) (past : History p u c)

theorem transcript_height :
    Transport.height (Wire.emit g
      (Parallel.compile (Translate.transcript T i xs)) past) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Translate.transcript, Parallel.compile, Wire.emit, Transport.height]
    exact ih

section
variable {X : Type}
variable {D M S R C Z : Type} [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
set_option warn.classDefReducibility false in
attribute [local instance 2000] Classical.typeDecidableEq
def straightTree (_V : Transport.View u c D M S R C) (e : Finset Z) (f : X → Unitary Z) (us : List X) :
    Branch.Tree (Z × DB (D × M × S) R) (GHS5.Slot u c) M (Z ⊕ Option (D × M × S))
      ((GHS5.Slot u c → M) × (GHS5.Slot u c → R) × Bool) Prod.fst :=
  sequence (e ×ˢ Finset.univ) (us.map fun x => Ports.work (f x))

private theorem stepTree (V : Transport.View u c D M S R C) (e : Finset Z) (f : X → Unitary Z)
    (x : X) (xs : List X) (a : Code u c D M S R C M Z)
    (h : Transport.realize V a [] = straightTree V e f xs) :
    Transport.realize V (.gate (f x) a) [] = straightTree V e f (x :: xs) := by
  rw [Transport.realize, h, straightTree, straightTree, List.map_cons, sequence]
end

variable [LinearOrder (Derive p)]

theorem transcript_realize (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p)) :
    Transport.realize (Z:=Wires p w) V (Wire.emit g
      (Parallel.compile (Translate.transcript T i xs)) past) [] =
      straightTree V (finish p i)
        (Translate.meaning T) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Translate.transcript, Parallel.compile, Wire.emit]
    exact stepTree V (finish p i) (Translate.meaning T) x xs _ ih

end
end Frodo.Security.SeedOnly.UniformGate.Physical
