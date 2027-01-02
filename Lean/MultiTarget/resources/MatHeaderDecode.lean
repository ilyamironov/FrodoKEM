import MatHeaderProgram
import PhysStraight

/-! Decode public replies in order. An excess challenge terminates the
program with the empty acceptance event, exactly as in Wire.emit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

variable [NeZero u]

def allowed : Opcode p → Bool
  | .transform | .observe | .decap _ | .submit => false
  | _ => true

def Supported (xs : List (Opcode p)) := ∀ op ∈ xs, allowed op = true

@[simp] theorem supported_nil : Supported ([] : List (Opcode p)) := by simp [Supported]

@[simp] theorem supported_cons {op : Opcode p} {xs : List (Opcode p)} :
    Supported (op::xs) ↔ allowed op = true ∧ Supported xs := by simp [Supported]

def advance (r : Cursors p w u) (op : Opcode p) :
    Option (Option (Cmd p w) × Cursors p w u) :=
  match op with
  | .read v => some (some (.read v r.target),r)
  | .swap v t => some (some (.swap v t r.target),r)
  | _ => (Translate.next r op).map (fun d => (d.1.map Cmd.basic,d.2))

def prepend (T : Table p) (g : Option (Cmd p w)) (k : Act p w u) : Act p w u :=
  match g with
  | none => k
  | some x => .gate (meaning T x) k

theorem advance_ok (T : Table p) (k : Cursors p w u → Act p w u)
    (r : Cursors p w u) (op : Opcode p) (ok : allowed op = true) (ne : op ≠ .challenge) :
    ∃ a s, advance r op = some (a,s) ∧ Source.step T r k op = prepend T a (k s) := by
  cases op <;> try contradiction
  all_goals try exact ⟨_,_,rfl,rfl⟩
  rename_i i
  by_cases h : r.reply i = true
  · refine ⟨some (.basic (.action (.flip r.target))),r,?_,?_⟩
    · simp [advance,Translate.next,h]
    · rw [Source.step,ite_eq_left h]; rfl
  · refine ⟨none,r,?_,?_⟩
    · simp [advance,Translate.next,h]
    · rw [Source.step,ite_eq_right h]; rfl

abbrev Request (p : Profile) (u c : ℕ) := GHS5.Slot u c → Source.Cipher p × Field p
abbrev Stream (p : Profile) (w : ℕ) := List (Cmd p w) × Option (Fin (w+1))

def decode (v : Request p u c) :
    List (Opcode p) → Cursors p w u → History p u c → Stream p w
  | [], r, _ => ([],some r.target)
  | op :: xs, r, past =>
    if r.skip then decode v xs {r with skip := false} past
    else match op with
    | .challenge =>
      if room : (past.entries r.user).length < c then
        let z := v (r.user,⟨_,room⟩)
        decode v xs {r with reply := challengeBits z} (past.record r.user z.1 room)
      else ([],none)
    | _ =>
      match advance r op with
      | none => ([],none)
      | some (a,s) =>
        let rest := decode v xs s past
        (a.toList ++ rest.1,rest.2)

theorem decode_length (v : Request p u c) (xs : List (Opcode p)) (r : Cursors p w u)
    (past : History p u c) : (decode v xs r past).1.length ≤ xs.length := by
  induction xs generalizing r past with
  | nil => rfl
  | cons op xs ih =>
    rw [List.length_cons,decode.eq_def]
    simp only
    split
    · exact Nat.le_succ_of_le (ih _ _)
    split
    · split
      · exact Nat.le_succ_of_le (ih _ _)
      · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · rename_i g s _
        cases g
        · exact Nat.le_succ_of_le (ih _ _)
        · exact Nat.succ_le_succ (ih _ _)

theorem height (T : Table p) (xs : List (Opcode p)) (r : Cursors p w u)
    (g : G₁ p) (past : History p u c) (hs : Supported xs) :
    Transport.height (Wire.emit g (Parallel.compile (Source.run T xs r)) past) = 0 := by
  induction xs generalizing r past with
  | nil => rfl
  | cons op xs ih =>
    obtain ⟨ok,h⟩ := supported_cons.mp hs
    rw [Source.run]
    split
    · exact ih _ _ h
    by_cases he : op = .challenge
    · subst op
      rw [Source.step,Parallel.compile,Wire.emit]
      split
      · rw [Transport.height]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => (ih _ _ h).le)
      · rfl
    obtain ⟨a,s,_,eq⟩ := advance_ok T (Source.run T xs) r op ok he
    rw [eq]
    cases a with
    | none => exact ih _ _ h
    | some a =>
      rw [prepend,Parallel.compile,Wire.emit,Transport.height]
      exact ih _ _ h

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
