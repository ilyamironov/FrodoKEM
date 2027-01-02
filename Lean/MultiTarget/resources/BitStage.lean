import StageKeys
import StructPortTape
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-! Compute individual adaptive load and match predicates directly at the
oracle port. The digest used in the second address is the claimed digest.
Equality with the actual digest is tested separately, coherently. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage.Direct
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle MatrixOracle.Fetch
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8500
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {h : Tape p} {T : Table p}
abbrev Key (p : Profile) := Figure5QuantumCPA.Addr p
abbrev Code (p : Profile) := List (Op p 4)

def toggle (b z : Bool) := if b then !z else z

def work (a b z : Bool) : Bits 4 := fun i =>
  if i = 0 then false else if i = 1 then a else if i = 2 then b else z

def state (p : Profile) (a b z : Bool) : Register p 4 := ((initial p 0).1,work a b z)

private theorem first (a b z : Bool) : Local.flip 1 (work a b z) = work (!a) b z := by
  funext i; fin_cases i <;> rfl
private theorem second (a b z : Bool) : Local.flip 2 (work a b z) = work a (!b) z := by
  funext i; fin_cases i <;> rfl
private theorem last (a b z : Bool) : Local.flip 3 (work a b z) = work a b (!z) := by
  funext i; fin_cases i <;> rfl

def compareRow (i : Fin 4) (x : Key p) (v : Field p) : Code p :=
  ask (request (.inr x)) 0 ++ [.privateHash] ++ reads i [k x (privateCode p v)] ++
    [.privateHash] ++ ask (request (.inr x)) 0

theorem compare_ok (i : Fin 4) (hi : 0 ≠ i) (x : Key p) (v : Field p)
    (a b z : Bool) : Pull h T (compareRow i x v) (state p a b z)
      ((initial p 0).1,if h x = v then Local.flip i (work a b z) else work a b z) := by
  let r : RowID p := .inr x
  have left := ask_move (h:=h) (T:=T) (request r) (initial p 0).1 0 (work a b z) rfl
  rw [Equiv.swap_apply_left] at left
  have test := reads_ok (h:=h) (T:=T) i [k x (privateCode p v)] (by simp)
    (MatrixOracle.Fetch.reply h T r) (work a b z)
  have eq : MatrixOracle.Fetch.reply h T r ∈ [k x (privateCode p v)] ↔ h x = v := by
    simp only [List.mem_singleton, r, MatrixOracle.Fetch.reply, k, Prod.mk.injEq, (privateCode p).injective.eq_iff,
      true_and]
  simp only [eq] at test
  have right := ask_move (h:=h) (T:=T) (request r) (request r) 0
    (if h x = v then Local.flip i (work a b z) else work a b z)
    (by split <;> simp [Local.flip,hi,work])
  rw [Equiv.swap_apply_right] at right
  exact ((((left.next (read_row h T r _)).next test).next (erase_row h T r _)).next right)

private theorem one (x : Key p) (v : Field p) (a b z : Bool) :
    Pull h T (compareRow 1 x v) (state p a b z)
      (state p (toggle (decide (h x = v)) a) b z) := by
  have e := compare_ok (h:=h) (T:=T) 1 (by decide) x v a b z
  rw [first] at e
  by_cases t : h x = v <;> simpa [state,toggle,t] using e

private theorem two (x : Key p) (v : Field p) (a b z : Bool) :
    Pull h T (compareRow 2 x v) (state p a b z)
      (state p a (toggle (decide (h x = v)) b) z) := by
  have e := compare_ok (h:=h) (T:=T) 2 (by decide) x v a b z
  rw [second] at e
  by_cases t : h x = v <;> simpa [state,toggle,t] using e

private theorem both (a b z : Bool) :
    Pull h T [.localGate (.ccx 1 2 3)] (state p a b z) (state p a b (toggle (a && b) z)) := by
  intro ψ
  change ψ (Local.toggle 3 (fun r => r.2 1 && r.2 2)
    (state p a b (toggle (a && b) z))) = _
  have l (t : Bool) : work a b t 1 = a := rfl
  have r (t : Bool) : work a b t 2 = b := rfl
  cases a <;> cases b <;> simp [Local.toggle,state,toggle,l,r,last]

def check : MatchKey p → Code p
  | .known b => if b then [.localGate (.x 3)] else []
  | .digest pk d => compareRow 3 (.inl pk) d

theorem check_ok (m : MatchKey p) (z : Bool) :
    Pull h T (check m) (state p false false z)
      (state p false false (toggle (matchValue h m) z)) := by
  cases m with
  | known b =>
    cases b
    · intro ψ; rfl
    · intro ψ
      change ψ ((initial p 0).1,Local.flip 3 (work false false (!z))) = _
      rw [last,Bool.not_not]; rfl
  | digest pk d =>
    have e := compare_ok (h:=h) (T:=T) 3 (by decide) (.inl pk) d false false z
    rw [last] at e
    change Pull h T (compareRow 3 (.inl pk) d) _ (state p false false
      (toggle (decide (h (.inl pk) = d)) z))
    by_cases t : h (.inl pk) = d <;> simpa [state,toggle,t] using e

def code : LoadKey p → Code p
  | .check m => check m
  | .derive pk d m s y =>
    let firstTest := compareRow 1 (.inl pk) d
    let secondTest := compareRow 2 (.inr (.inl (d,m,s))) y
    firstTest ++ secondTest ++ [.localGate (.ccx 1 2 3)] ++ secondTest ++ firstTest

private theorem init (b : Bool) : toggle b false = b := by cases b <;> rfl
private theorem clear (b : Bool) : toggle b b = false := by cases b <;> rfl

theorem clean (key : LoadKey p) (z : Bool) :
    Pull h T (code key) (state p false false z)
      (state p false false (toggle (loadValue h key) z)) := by
  cases key with
  | check m => exact check_ok m z
  | derive pk d m s y =>
    have eq : loadValue h (.derive pk d m s y) =
        (decide (h (.inl pk) = d) && decide (h (.inr (.inl (d,m,s))) = y)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [loadValue,Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq]
      change h (.inl pk) = d ∧ h (.inr (.inl (h (.inl pk),m,s))) = y ↔
        h (.inl pk) = d ∧ h (.inr (.inl (d,m,s))) = y
      exact and_congr_right (fun e => by rw [e])
    rw [eq]
    have e := one (h:=h) (T:=T) (.inl pk) d false false z
    have f := e.next (two (.inr (.inl (d,m,s))) y _ _ _)
    have g := (f.next (both _ _ _)).next (two (.inr (.inl (d,m,s))) y _ _ _)
    simpa only [code,init,clear] using g.next (one (.inl pk) d _ _ _)

def tokens (key : LoadKey p) := StructPort.stream (w:=3) (code key)

theorem parsed (h : Tape p) (T : Table p) (key : LoadKey p) (z : Bool) :
    ∀ ψ, Assembly.gate h T (parse 3 (tokens key)).boot ψ
      (state p false false (toggle (loadValue h key) z)) = ψ (state p false false z) := by
  rw [tokens,StructPort.parse_stream]
  exact clean key z

def repeats : LoadKey p → ℕ
  | .check (.known _) => 0
  | .check (.digest ..) => 1
  | .derive .. => 4

def extra : LoadKey p → ℕ
  | .check (.known b) => if b then 1 else 0
  | .check (.digest ..) => 0
  | .derive .. => 1

theorem instructions (key : LoadKey p) : (code key).length = 9*repeats key + extra key := by
  rcases key with (_|⟨_,_⟩)|⟨_,_,_,_,_⟩
  · rename_i b; cases b <;> rfl
  · rfl
  · rfl

theorem tokens_le (key : LoadKey p) : (tokens key).length ≤ 570 := by
  apply (StructPort.stream_length (w:=3) (code key)).trans
  rw [instructions]
  rcases key with (_|⟨_,_⟩)|⟨_,_,_,_,_⟩
  · rename_i b; cases b <;> simp [extra,repeats]
  · simp [extra,repeats]
  · simp [extra,repeats]

theorem oracle_cost (key : LoadKey p) (shared : ℕ) :
    (block (code key)).weighted 1 shared 0 = 2 * repeats key := by
  let count : Op p 4 → ℕ
    | .privateHash => 1
    | .shared => shared
    | _ => 0
  have eq (xs : Code p) : (block xs).weighted 1 shared 0 = (xs.map count).sum := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      have h₁ : o.lower.weighted 1 shared 0 = count o := by
        cases o with
        | localGate g => cases g <;> rfl
        | _ => rfl
      exact congrArg₂ (· + ·) h₁ ih
  rw [eq]
  rcases key with (_|⟨_,_⟩)|⟨_,_,_,_,_⟩
  · rename_i b; cases b <;> simp [code,check,count,repeats]
  · simp [code,check,compareRow,ask,reads,count,repeats]
  · simp [code,compareRow,ask,reads,count,repeats]

def rowGates (port hash : ℕ) := 2*localRate port + 4 + (6*port+3) + 2*hash

theorem physical (key : LoadKey p) (q : ℕ) :
    blockPhysical q (code key) =
      repeats key * rowGates (portWidth p) ((Op.privateHash (p:=p) (w:=4)).physical q) +
      extra key + 1 := by
  rcases key with (_|⟨_,_⟩)|⟨_,_,_,_,_⟩
  · rename_i b; cases b <;> simp [extra,repeats,blockPhysical,code,check,Op.physical,Local.gates]
  · simp only [code,check,compareRow,ask,reads,blockPhysical,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Op.physical,Local.gates,
      repeats,extra,rowGates]; omega
  · simp only [code,compareRow,ask,reads,blockPhysical,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Op.physical,Local.gates,
      repeats,extra,rowGates]; omega

theorem primitive_bound (key : LoadKey p) (q : ℕ) :
    blockPhysical q (code key) ≤
      4*rowGates (portWidth p) (queryWork q (Figure5LimitedEncoding.bits p)) + 2 := by
  rw [physical]
  have r : repeats key ≤ 4 := by cases key with
    | check m => cases m <;> simp [repeats]
    | derive => simp [repeats]
  have e : extra key ≤ 1 := by
    rcases key with (_|⟨_,_⟩)|⟨_,_,_,_,_⟩
    · rename_i b; cases b <;> simp [extra]
    · simp [extra]
    · simp [extra]
  have cost : (Op.privateHash (p:=p) (w:=4)).physical q ≤
      queryWork q (Figure5LimitedEncoding.bits p) := UniformGate.hash_cost p q
  unfold rowGates
  rw [Nat.add_assoc _ (extra key)]
  gcongr; omega

end
end Frodo.Security.SeedOnly.UniformGate.Stage.Direct
