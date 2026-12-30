import PhysStraight
import PhysFlat

/-! Challenge instructions have fixed replies in the public monitor.
Decode the reply at the next slot for the requested user, updating the
same public history as the source interpreter. An over-cap request or
an unsupported opcode rejects the transcript. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source QuantumChallengeCell
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ} [NeZero u]

def replies (v : GHS5.Slot u c → Source.Cipher p × Field p) :
    List (Opcode p) → Cursors p w u → History p u c →
      Option (List (Translate.Command w) × Fin (w+1))
  | [], r, _ => some ([],r.target)
  | op :: xs, r, past =>
    if r.skip then replies v xs {r with skip := false} past
    else match op with
    | .challenge =>
      if room : (past.entries r.user).length < c then
        let z := v (r.user,⟨_,room⟩)
        replies v xs {r with reply := challengeBits z} (past.record r.user z.1 room)
      else none
    | _ => do
      let (a,s) ← Translate.next r op
      let (ys,i) ← replies v xs s past
      return (a.toList ++ ys,i)

theorem replies_length (v : GHS5.Slot u c → Source.Cipher p × Field p)
    (xs : List (Opcode p)) (r : Cursors p w u) (past : History p u c)
    (ys : List (Translate.Command w)) (i : Fin (w+1))
    (ok : replies v xs r past = some (ys,i)) : ys.length ≤ xs.length := by
  induction xs generalizing r past ys i with
  | nil =>
    simp only [replies,Option.some.injEq,Prod.mk.injEq] at ok
    exact ok.1 ▸ le_rfl
  | cons op xs ih =>
    rw [replies.eq_def] at ok
    simp only at ok
    split at ok
    · exact Nat.le_succ_of_le (ih _ _ _ _ ok)
    split at ok
    · split at ok
      · exact Nat.le_succ_of_le (ih _ _ _ _ ok)
      · contradiction
    · cases hn : Translate.next r op with
      | none => simp [hn] at ok
      | some pair =>
        obtain ⟨a,s⟩ := pair
        cases hd : replies v xs s past with
        | none => simp [hn,hd] at ok
        | some pair =>
          obtain ⟨tail,j⟩ := pair
          simp [hn,hd] at ok
          obtain ⟨rfl,rfl⟩ := ok
          have h := ih _ _ _ _ hd
          cases a
          · exact Nat.le_succ_of_le h
          · exact Nat.succ_le_succ h

variable [LinearOrder (Derive p)]

theorem replies_realize (T : Table p) (xs : List (Opcode p)) (r : Cursors p w u) (g : G₁ p)
    (past : History p u c) (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p))
    (ys : List (Translate.Command w)) (i : Fin (w+1))
    (ok : replies (fun j => ((V.body j,V.salt j),V.ret j)) xs r past = some (ys,i))
    (l : List (GHS5.Slot u c)) :
    Transport.realize V (Wire.emit g (Parallel.compile (Source.run T xs r)) past) l =
      straight Prod.fst T i ys := by
  induction xs generalizing r past ys i l with
  | nil =>
    simp only [replies,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | cons op xs ih =>
    rw [replies.eq_def] at ok
    simp only at ok
    rw [Source.run]
    split
    · rename_i skip
      rw [ite_eq_left skip] at ok
      exact ih _ _ _ _ ok _
    · rename_i skip
      rw [ite_eq_right skip] at ok
      split at ok
      · split at ok
        · rename_i room
          rw [Source.step,Parallel.compile,Wire.emit,dite_eq_left room,Transport.realize]
          exact ih _ _ _ _ ok _
        · contradiction
      · cases hn : Translate.next r op with
        | none => simp [hn] at ok
        | some pair =>
          obtain ⟨a,s⟩ := pair
          rw [Translate.step_ok T _ _ _ _ _ hn]
          cases hd : replies (fun j => ((V.body j,V.salt j),V.ret j)) xs s past with
          | none => simp [hn,hd] at ok
          | some pair =>
            obtain ⟨tail,j⟩ := pair
            simp [hn,hd] at ok
            obtain ⟨rfl,rfl⟩ := ok
            cases a with
            | none => exact ih _ _ _ _ hd _
            | some x =>
              rw [Translate.prepend,Parallel.compile,Wire.emit,Transport.realize,ih _ _ _ _ hd l]
              rfl

end
end Frodo.Security.SeedOnly.UniformGate.Physical
