import RouteEmbedRecord

/-! A save at a fixed depth, under any number of preceding records. The
forks carry the same operation on every arm, so no code is duplicated. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Simulation Control Control.Structural
open Frodo.KEM (Profile)
open Source.Adaptive.Observation
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 78000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] stream
variable {p : Profile} {w a H d q k : ℕ}

section Recursive
variable {I Y : Type} [Fintype I] [Fintype Y] (z : Y) (f : I → Y)

def save : (d : ℕ) → Fin d → Inst I Y d
  | 0, i => Fin.elim0 i
  | d+1, i => Fin.cases (.save f) (fun j => .fork (fun _ => save d j)) i

def savePerm : (d : ℕ) → Fin d → Equiv.Perm (Space I Y d)
  | 0, i => Fin.elim0 i
  | d+1, i => Fin.cases (recordPerm z f d)
      (fun j => Equiv.prodCongr (Equiv.refl Y) (savePerm d j)) i

theorem save_eval (d : ℕ) (i : Fin d) :
    (save f d i).eval z = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (savePerm z f d i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    intro j
    simp only [save,savePerm,Fin.cases_succ,Inst.eval,ih]
    apply LinearIsometryEquiv.ext
    intro v
    ext x
    rfl

theorem save_visible (d : ℕ) (i : Fin d) (x : Space I Y d) :
    visible I Y d (savePerm z f d i x) = visible I Y d x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact ih j x.2

theorem save_history (d : ℕ) (i : Fin d) (x : Space I Y d) :
    history z d (savePerm z f d i x) i = Equiv.swap z (f (visible I Y d x)) (history z d x i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact ih j x.2

theorem save_other (d : ℕ) (i : Fin d) (x : Space I Y d) (l : ℕ) (hl : l ≠ i.val) :
    history z d (savePerm z f d i x) l = history z d x l := by
  induction d generalizing l with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    revert hl
    refine Fin.cases ?_ ?_ i
    · cases l with
      | zero => exact fun h => (h rfl).elim
      | succ l => intro; rfl
    intro j
    cases l with
    | zero => intro; rfl
    | succ l => intro h; exact ih j x.2 l (fun e => h (congrArg Nat.succ e))

end Recursive

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable
    (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q : ℕ)
    (m : HeaderGate.Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin d)

def observed (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w))
    (x : Base p w) := out ((Source.Translate.reorder p w x.2.1).2 target)

theorem save_atom (cap : d ≤ H) :
    Routed.Atom (w:=Source.Translate.width p w + extra p w a q H k)
      (layout cx q H k m₀ z cap) t T (fun x => cost p w d x ≤ q) (fun x => cost p w d x ≤ q)
      ((save (observed out target) d i).eval z)
      (stream a q m z out target (Fin.castLE cap i)) := by
  let f := observed out target
  rw [save_eval]
  refine Record.perm_columns (layout cx q H k m₀ z cap) (fun x => cost p w d x ≤ q)
    (savePerm z f d i) ?_ (Assembly.gate t T (block (stream a q m z out target (Fin.castLE cap i))))
    (label cx q H k m₀ z) rfl ?_
  · intro x hx
    unfold cost SparseDB.recordWeight
    rw [Function.comp_apply,save_visible]
    exact hx
  · intro x ψ
    exact pull t T cx q m m₀ z out target (Fin.castLE cap i) x (savePerm z f d i x)
      (save_visible z f d i x) (save_history z f d i x)
      (fun j hj => save_other z f d i x j (fun e => hj (Fin.ext e))) ψ

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
