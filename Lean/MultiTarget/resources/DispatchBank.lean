import Dispatch

/-! Import all history bits into a work register by CNOT. An ordinary
circuit can then compute addresses and predicates from the history.
This operation also erases that register after its last use. -/
namespace Frodo.Security.SeedOnly.PrivateCoins.Dispatch
open Frodo Figure5Expansion QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500
set_option linter.unusedSectionVars false

variable {p : Profile} {Y R : Type} [Fintype Y] [Fintype R] {w : ℕ}

abbrev Bank (w : ℕ) (R : Type) := (Fin w → Bool) × R

def toggle (i : Fin w) (z : Bank w R) : Bank w R :=
  (fun j => if j = i then !z.1 j else z.1 j,z.2)

theorem toggle_inv (i : Fin w) (z : Bank w R) : toggle i (toggle i z) = z := by
  apply Prod.ext
  · funext j
    by_cases eq : j = i <;> simp [toggle,eq]
  · rfl

def flipGate (i : Fin w) : Unitary (Bank w R) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (⟨toggle i,toggle i,toggle_inv i,toggle_inv i⟩ : Equiv.Perm (Bank w R))

def bank : List (Fin w) → Dispatch p Y (Bank w R) w
  | [] => .common (.block (.fixed (LinearIsometryEquiv.refl ℂ _)))
  | i :: tail => .seq (.enable i (flipGate i)) (bank tail)

private theorem bank_action (l : List (Fin w)) (uniq : l.Nodup) (bits : Fin w → Bool)
    (h : Tape p) (T : Table p) (v : State (Bank w R)) (a : Fin w → Bool) (r : R) :
    (((bank (Y:=Y) l).atBits bits).lower h).run T v (a,r) =
      v (fun j => if j ∈ l then a j ^^ bits j else a j,r) := by
  induction l generalizing v with
  | nil => simp [bank,atBits,Program.lower,Shared.Circuit.run]
  | cons i tail ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp uniq
    simp only [bank,atBits,Program.lower,Shared.Circuit.run,
      LinearIsometryEquiv.trans_apply,ih rest]
    cases flag : bits i with
    | false =>
      simp only [switch,Bool.false_eq_true,ite_false]
      apply congrArg v
      apply Prod.ext
      · funext j
        by_cases e : j = i
        · subst j; simp [notin,flag]
        · simp [e]
      · rfl
    | true =>
      simp only [switch,ite_true]
      change v (toggle i ((fun j => if j ∈ tail then a j ^^ bits j else a j),r)) = _
      apply congrArg v
      apply Prod.ext
      · funext j
        by_cases e : j = i
        · subst j; simp [toggle,notin,flag]
        · simp [toggle,e]
      · rfl

def copyBits : Dispatch p Y (Bank w R) w := bank (List.finRange w)

theorem copy_apply (code : Y ↪ (Fin w → Bool)) (h : Tape p) (T : Table p)
    (v : State (Y × Bank w R)) (y : Y) (a : Fin w → Bool) (r : R) :
    ((copyBits.compile code).lower h).run T v (y,a,r) = v (y,(fun j => a j ^^ code y j),r) := by
  rw [compile_run,act_apply,copyBits,bank_action _ (List.nodup_finRange w)]
  simp only [List.mem_finRange,ite_true]
  rfl

theorem copy_twice (code : Y ↪ (Fin w → Bool)) (h : Tape p) (T : Table p)
    (v : State (Y × Bank w R)) :
    let U := ((copyBits.compile code).lower h).run T
    U (U v) = v := by
  intro U
  ext ⟨y,a,r⟩
  unfold U
  rw [copy_apply,copy_apply]
  simp

private theorem bank_cost (l : List (Fin w)) (h : Tape p) :
    let a : Dispatch p Y (Bank w R) w := bank l
    a.calls = 0 ∧ a.queries h = 0 ∧ a.locals h = l.length + 1 := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨hc,hq,hl⟩ := ih
    simp only [bank,calls,queries,locals,hc,hq,hl,List.length_cons]
    refine ⟨trivial,trivial,?_⟩
    omega

/-- One controlled bit flip per wire, plus the terminating identity. -/
theorem copy_cost (code : Y ↪ (Fin w → Bool)) (h : Tape p) :
    let a : Program p (Y × Bank w R) := copyBits.compile code
    a.calls = 0 ∧ (a.lower h).queries = 0 ∧ (a.lower h).locals = w + 1 := by
  simp only [compile_calls,compile_queries,compile_locals,copyBits]
  simpa only [List.length_finRange] using bank_cost (Y:=Y) (R:=R) (List.finRange w) h

end
end Frodo.Security.SeedOnly.PrivateCoins.Dispatch
