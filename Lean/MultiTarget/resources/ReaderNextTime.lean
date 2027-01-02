import ReaderNextClock
import ReaderGuardKey

/-! Verify the phase tests and clock updates directly against the ranks
of live wires. A clipped field is encoded only after the clock moves. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Source.Adaptive.Readout
open Control.Structural (Pass)
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {b w u q : ℕ} {p : Profile}

theorem mark_eq (v : Pulse.Phase b) :
    markers b (Rank.position v) =
      (decide (Pulse.phase v = .boot),decide (Pulse.phase v = .pre 0),
        decide (Pulse.phase v = .post 0)) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    rcases v with ⟨_|_,_|⟨_|i,h⟩⟩ <;> simp [markers,Pulse.phase]; omega
  · apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
      rcases v with ⟨_|_,_|⟨_|i,h⟩⟩ <;> simp [markers,Pulse.phase] <;> omega

theorem pass_id (v : Pulse.Phase b) : Pulse.encode b (Pulse.phase v) = v := by
  have h (i : Fin (b+1)) : Pulse.stopAt b i.val = i := Fin.ext (min_eq_left (by omega))
  rcases v with ⟨_|_,_|j⟩ <;> simp [Pulse.phase,Pulse.encode,h]

theorem pass_step (v : Pulse.Phase b) :
    stepNum b (Rank.position v) =
      Rank.position (Pulse.encode b (Control.Structural.advance (Pulse.phase v))) := by
  rcases v with ⟨_|_,_|⟨_|i,h⟩⟩ <;>
    simp [stepNum,Pulse.phase,Pulse.encode,Control.Structural.advance,Pulse.stopAt] <;>
    first | omega | split <;> omega

theorem rank_clock (A : Pass) (i r : ℕ) :
    shifted b (Rank.position (Pulse.encode b A)) i r =
      Rank.position (some (Pulse.clock b A i r)) := by
  simp only [Pulse.clock,Rank.position_some,Rank.position_pair,Rank.position_fin,
    Fintype.card_prod,Fintype.card_fin,Pulse.stopAt,shifted]

theorem rank_same {T : Type} [Fintype T] [Rank T] (x y : T) :
    (decide (Rank.position x = Rank.position y)) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => (Rank.enum T).symm.injective (Fin.ext h),congrArg Rank.position⟩

theorem rank_absent (j : Option (Pulse.Time b)) :
    decide (Rank.position j = 0) = j.isNone := by
  cases j <;> simp

theorem number_some {T : Type} (v : Radix T) (x : Option T) (y : T) :
    v.number x = v.number (some y) ↔ x = some y := by
  cases x with
  | none => simp [Radix.number]
  | some x =>
    simp only [Radix.number, Nat.add_right_cancel_iff,Option.some.injEq]
    exact ⟨fun h => v.read.symm.injective (Fin.ext h),fun h => by rw [h]⟩

theorem choose_eq (i : ℕ) (y : Pulse.Code p w u) (r : ℕ) :
    (decide ((Radix.code p w u).number ((chooseAt p w u q i).map Prod.fst) =
        (Radix.code p w u).number (some y)) &&
      decide ((((chooseAt p w u q i).map (fun x => x.2.val)).getD 0) = min r (4*q))) =
      predicate p w u q i (some (y,r)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,number_some,predicate,keyOf]
  rcases chooseAt p w u q i with _|⟨z,k⟩
  · simp
  · simp only [Option.map_some,Option.getD_some,Option.some.injEq,Prod.mk.injEq,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.symm,(Fin.ext h.2).symm⟩,
      fun h => ⟨h.1.symm,congrArg Fin.val h.2.symm⟩⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
