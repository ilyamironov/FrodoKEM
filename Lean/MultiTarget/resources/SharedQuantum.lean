import Shared
import Storage

/-!
# Coherent calls with a fixed workspace and a common tagged table

The only instruction supplied by the oracle is an XOR of the row
encoding. Wire permutations are fixed before the table is chosen.
-/
namespace Frodo.Security.Shared
open Frodo Figure5Profile Figure5Expansion Figure5Matching
open QuantumPuncture Rewind RewindAmplify
open Frodo.KEM (Profile)
open GHS25.Selector
open GHSFrodo
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 5000

variable {p : Profile} {I H : Type} [Fintype I] [Fintype H] {b : ℕ}

def query (e : I ≃ QROM.Basis (Address p) H b)
    (code : Answer p ↪ QROM.Word b) (T : Table p) : Unitary I :=
  Multiplex.relabel e (Reprogram.controlled (fun _ _ v => code v) (read T))

theorem query_apply (e : I ≃ QROM.Basis (Address p) H b)
    (code : Answer p ↪ QROM.Word b) (T : Table p) (ψ : State I)
    (a : Address p) (y : QROM.Word b) (h : H) :
    query e code T ψ (e.symm (a,y,h)) =
      ψ (e.symm (a,QROM.wordXor y (code (read T a)),h)) := by
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : D (query e code T ψ) =
      Reprogram.controlled (fun _ _ v => code v) (read T) (D ψ) := by
    simp only [D, query, Multiplex.relabel, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun v : State (QROM.Basis (Address p) H b) => v (a,y,h)) eq

theorem query_reversible (e : I ≃ QROM.Basis (Address p) H b)
    (code : Answer p ↪ QROM.Word b) :
    Multiplex.Reversible (fun T : RawTable p => query e code (unpack p T)) 1 := by
  let get := fun (a : Address p) (_ : H) (v : Buffers p) => code (project a v)
  have same (T : RawTable p) : query e code (unpack p T) =
      Multiplex.relabel e (Reprogram.controlled get T) := by
    unfold query
    apply congrArg (Multiplex.relabel e)
    apply LinearIsometryEquiv.ext
    intro ψ
    ext ⟨a,y,h⟩
    change ψ (a, QROM.wordXor y (code (read (unpack p T) a)), h) =
      ψ (a, QROM.wordXor y (code (project a (T a))), h)
    rw [read_unpack]
  simp_rw [same]
  exact Multiplex.Reversible.relabelled e (Reprogram.Reversible.xor get)

/-- A circuit has no table field, preparation advice depending on the
table, or variable readout chosen by examining the oracle. -/
inductive Circuit (p : Profile) (I : Type) [Fintype I] : Type 1
  | fixed (U : Unitary I)
  | lookup {H : Type} [Fintype H] {b : ℕ} (e : I ≃ QROM.Basis (Address p) H b)
      (code : Answer p ↪ QROM.Word b)
  | seq (a b : Circuit p I)
  | inverse (a : Circuit p I)

namespace Circuit

def run (T : Table p) : Circuit p I → Unitary I
  | .fixed U => U
  | @Circuit.lookup _ _ _ H _ b e code => query (H:=H) (b:=b) e code T
  | .seq a b => (run T a).trans (run T b)
  | .inverse a => (run T a).symm

def charge (q l : ℕ) : Circuit p I → ℕ
  | .fixed _ => l
  | @Circuit.lookup _ _ _ _ _ _ _ _ => q
  | .seq a b => charge q l a + charge q l b
  | .inverse a => charge q l a

def queries (a : Circuit p I) := a.charge 1 0
def locals (a : Circuit p I) := a.charge 0 1

theorem price (a : Circuit p I) (x y : ℕ) :
    a.charge x y = classicalWork a.queries a.locals x y := by
  unfold classicalWork queries locals
  induction a with
  | fixed | lookup => simp [charge]
  | inverse _ ih => exact ih
  | seq a b ha hb => rw [charge, ha, hb, charge, charge]; ring

theorem reversible (a : Circuit p I) :
    Multiplex.Reversible (fun T : RawTable p => run (unpack p T) a) a.queries := by
  induction a with
  | fixed U => exact Multiplex.Reversible.constant U
  | lookup e code => exact query_reversible e code
  | seq _ _ ha hb => exact Multiplex.Reversible.append ha hb
  | inverse a ih => exact ⟨ih.backward, ih.forward⟩

theorem independent (a : Circuit p I) (h : a.queries = 0) (T U : Table p) :
    run T a = run U a := by
  unfold queries at h
  induction a with
  | fixed => rfl
  | lookup => cases h
  | inverse _ ih => rw [run, run, ih h]
  | seq a b ha hb =>
    rw [charge] at h
    rw [run, run, ha (by omega), hb (by omega)]

/-- Reuse the same preparation and database wires for every invocation. -/
def amplify (a : Circuit p I) (i : I) (E : Finset I) : ℕ → Circuit p I
  | 0 => a
  | j+1 => .seq (amplify a i E j)
      (.seq (.fixed (phase E)) (.seq (.inverse a) (.seq (.fixed (phase {i}ᶜ)) a)))

theorem amplify_run (a : Circuit p I) (i : I) (E : Finset I) (j : ℕ) (T : Table p) :
    run T (a.amplify i E j) (EuclideanSpace.single i 1) =
      amplified (a.run T) i E j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [amplify, run, LinearIsometryEquiv.trans_apply, ih, RewindAmplify.amplified, reflectPrepared]

theorem amplify_cost (a : Circuit p I) (i : I) (E : Finset I) (j x y : ℕ) :
    (a.amplify i E j).charge x y = (2*j+1) * a.charge x y + 2*j*y := by
  induction j with
  | zero => simp [amplify]
  | succ j ih => simp only [amplify, charge, ih]; ring

theorem amplify_queries (a : Circuit p I) (i : I) (E : Finset I) (j : ℕ) :
    (a.amplify i E j).queries = (2*j+1)*a.queries := by
  simp [queries, amplify_cost]

theorem worst_work (a : Circuit p I) (i : I) (E : Finset I) {L : ℕ} (j : Fin L)
    (x y : ℕ) :
    (a.amplify i E j.val).charge x y ≤ work L a.queries a.locals x y := by
  rw [amplify_cost, price]
  unfold classicalWork work
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))

/-- The workspace includes the query and answer wires. The other bank is
for a fixed amount of scratch, independent of any table representation. -/
theorem workspace (I : Type) [Fintype I] (scratch : ℕ) :
    Nonempty (I ↪ (Fin (space (Nat.clog 2 (Fintype.card I)) scratch - scratch) → Bool)) := by
  rw [Storage.encoding, space, Nat.add_sub_cancel]
  exact le_rfl

end Circuit

end
end Frodo.Security.Shared
