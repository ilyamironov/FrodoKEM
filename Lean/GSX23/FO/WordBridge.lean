import FO.WordRev
import FO.RevScan

/-! Typed output words in the reversible scan, including challenge suppression. -/
noncomputable section
namespace FO.Poly.Word
open Rev

variable {M R C : Type}

theorem update_slot (p : Compare M R) (u : Input M R) (s : Mux .slot) (y : Option (M × R)) :
    run (s.update p u) (s.start M R,y) =
      (s.start M R,toggle (A:=M × R) (s.eval p u) y) := by
  rw [Mux.update_correct]
  simp [blank, toggle, Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem update_coin (p : Compare M R) (u : Input M R) (s : Mux .coin) (y : Option R) :
    run (s.update p u) (s.start M R,y) =
      (s.start M R,toggle (A:=R) (s.eval p u) y) := by
  rw [Mux.update_correct]
  simp [blank, toggle, Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem update_msg (p : Compare M R) (u : Input M R) (s : Mux .msg) (y : Option M) :
    run (s.update p u) (s.start M R,y) =
      (s.start M R,toggle (A:=M) (s.eval p u) y) := by
  rw [Mux.update_correct]
  simp [blank, toggle, Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- Compute ciphertext equality into a bit, use that bit to mask the
candidate, write the result to the output and undo the first two gates. -/
def protect [DecidableEq C] (c0 c : C) (v : Option M) : Gates ((Bool × Option M) × Option M) :=
  let test := left (V:=Option M) (left (V:=Option M) (Equiv.swap false (decide (c = c0))))
  let copy := left (V:=Option M) (controlled (fun b : Bool => toggle (if b then none else v)))
  [test, copy, controlled (fun w => toggle w.2), copy, test]

theorem protect_length [DecidableEq C] (c0 c : C) (v : Option M) :
    (protect c0 c v).length = 5 := rfl

theorem protect_correct [DecidableEq C] (c0 c : C) (v z : Option M) :
    run (protect c0 c v) ((false,none),z) =
      ((false,none),toggle (if c = c0 then none else v) z) := by
  simp [protect, left, controlled]
  simp [toggle]

end FO.Poly.Word
