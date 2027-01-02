import BitRecordPlace
import DispatchAdaptiveMeaning

/-! Exact physical implementation of the adaptive save-reply instruction.
A fixed diagram maps the live XOR-offset reply bytes to the corresponding
suffix of a record. It contains no private table or database controls. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord
open QuantumPuncture Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion PrivateCoins Rewind Assembly
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Source.Adaptive.Observation Source.Adaptive.Readout
open Physical.Suffix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {m b d n a k w H q : ℕ}

def cat {l : ℕ} (f : Format m b) (g : Format m l) : Format m (b+l) :=
  Fin.addCases f g

def lit (x : Bits b) : Format m b := fun i => .inl (x i)
def input (m : ℕ) : Format m m := Sum.inr

theorem render_cat {l : ℕ} (f : Format m b) (g : Format m l) (x : Bits m) :
    render (cat f g) x = concat (render f x,render g x) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [render,cat,high,low]

theorem render_lit (x : Bits b) (u : Bits m) : render (lit x) u = x := rfl
theorem render_input (x : Bits m) : render (input m) x = x := rfl

theorem offset_cat (x y : Bits m) (u v : Bits b) :
    Physical.offset (concat (x,u)) (concat (y,v)) =
      concat (Physical.offset x y,Physical.offset u v) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Physical.offset,QROM.wordXor,high,low]

def replyFormat (p : Profile) (w : ℕ) : Format (8*p.secBytes) (Physical.entryWidth p w) :=
  cat (lit (zero 1)) (cat (lit (zero _)) (input _))

def replyBits (m₀ m : Field p) := Physical.offset (bytes _ m₀) (bytes _ m)

theorem reply_exact (m₀ m : Field p) (w : ℕ) :
    render (replyFormat p w) (replyBits m₀ m) =
      Record.Sparse.entry (.inr m₀ : Physical.Entry p w) (.inr m) := by
  let l := 1+((Source.frameWidth p+(w+1))+(1+addressWidth p))
  change render (cat (lit (zero 1)) (cat (lit (zero l)) (input _))) _ =
    Physical.offset (concat (fun _ : Fin 1 => true,concat (zero l,bytes _ m₀)))
      (concat (fun _ : Fin 1 => true,concat (zero l,bytes _ m)))
  rw [render_cat,render_cat,render_lit,render_lit,render_input,offset_cat,offset_cat,
    Physical.offset_zero,Physical.offset_zero]
  rfl

/-- An arbitrary source register can be carried through this circuit. -/
def selectionFormat (m₀ : Field p) (w : ℕ) :
    Format (1+addressWidth p) (Physical.entryWidth p w) :=
  cat (lit (fun _ : Fin 1 => true))
    (cat (cat (lit (fun _ : Fin 1 => true)) (cat (lit (zero _)) (input _)))
      (lit (bytes _ m₀)))

def selectedBits (x : Option (Derive p)) := Physical.optional (Physical.address p) x

theorem selection_exact (m₀ : Field p) (w : ℕ) (x : Option (Derive p)) :
    render (selectionFormat m₀ w) (selectedBits x) =
      Record.Sparse.entry (.inr m₀ : Physical.Entry p w) (.inl (.inr x)) := by
  have a {l : ℕ} (y : Bits l) : Physical.offset (zero l) y = y := by
    funext i; simp [zero, Physical.offset,QROM.wordXor]
  have b {l : ℕ} (y : Bits l) : Physical.offset y (zero l) = y := by
    funext i; simp [zero, Physical.offset,QROM.wordXor]
  let l := Source.frameWidth p+(w+1)
  let c := 1+addressWidth p
  let top : Bits 1 := fun _ => true
  change render (cat (lit top) (cat (cat (lit top) (cat (lit (zero l)) (input c)))
      (lit (bytes _ m₀)))) (selectedBits x) =
    Physical.offset (concat (top,concat (zero (1+(l+c)),bytes _ m₀)))
      (concat (zero 1,concat (concat (top,concat (zero l,selectedBits x)),zero (8*p.secBytes))))
  simp only [render_cat,render_lit,render_input,offset_cat]
  rw [b,a,b]

section
variable {I Y : Type} [Fintype I] [Fintype Y]

theorem pulse_save (z : Y) (f : I → Y) (i : Fin d) :
    Pulse.saveAt z f i.val d =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Physical.HistoryGate.savePerm z f d i) := by
  rw [← Physical.HistoryGate.save_eval]
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    intro j
    simp only [Physical.HistoryGate.save,Fin.cases_succ,Control.Structural.Inst.eval,
      Fin.val_succ,Pulse.saveAt,ih]
    rfl
end

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def history (m₀ : Field p) (H : ℕ) (x : Physical.Label p w d) (i : Fin H) :=
  let e : Physical.Entry p w := .inr m₀
  Record.Sparse.entry e (Physical.history e d x i)

theorem update_history (m₀ : Field p) (i : Fin d) (cap : d ≤ H)
    (x : Physical.Label p w d) (out : Physical.Base p w → Physical.Entry p w)
    (f : Format m (Physical.entryWidth p w)) (v : Bits m)
    (eq : render f v =
      Record.Sparse.entry (.inr m₀) (out (Control.visible _ _ d x))) :
    let z : Physical.Entry p w := .inr m₀
    let y := Physical.HistoryGate.savePerm z out d i x
    let j := Fin.castLE cap i
    history m₀ H y = Function.update (history m₀ H x) j
      (Equiv.swap (zero (Physical.entryWidth p w)) (render f v) (history m₀ H x j)) := by
  intro z y j
  funext l
  by_cases he : l = j
  · subst l
    rw [Function.update_self,eq]
    change Record.Sparse.entry z (Physical.history z d y i.val) =
      Equiv.swap _ _ (Record.Sparse.entry z (Physical.history z d x i.val))
    rw [show zero (Physical.entryWidth p w) = Record.Sparse.entry z z from
      (Record.Sparse.entry_zero z).symm,Record.mapped]
    exact congrArg (Record.Sparse.entry z) (Physical.HistoryGate.save_history z out d i x)
  · rw [Function.update_of_ne he]
    exact congrArg (Record.Sparse.entry z) (Physical.HistoryGate.save_other z out d i x l.val
      (fun e => he (Fin.ext e)))

abbrev size (p : Profile) (w a q H k : ℕ) :=
  Source.Translate.width p w + (Physical.extra p w a q H k + 1)

def reply (p : Profile) (w a q : ℕ) (j : Fin H)
    (hk : aux (Physical.entryWidth p w) ≤ k) : List (Op p (size p w a q H k)) :=
  mounted p (Source.Translate.width p w) (Physical.tableWidth p a q) (replyFormat p w) j hk

theorem reply_budget (p : Profile) (w a q : ℕ) (j : Fin H)
    (hk : aux (Physical.entryWidth p w) ≤ k) (fee : ℕ) :
    (reply p w a q j hk).length ≤ gateBound (Physical.entryWidth p w) ∧
    blockPhysical fee (reply p w a q j hk) ≤ gateBound (Physical.entryWidth p w) + 1 :=
  resources ..

def response (x : Physical.Base p w) : Physical.Entry p w := .inr x.1

theorem reply_pull (h : Tape p) (T : Table p) (cx : Address (Derive p) a)
    (q : ℕ) (m₀ : Field p) (i : Fin d) (cap : d ≤ H)
    (hk : aux (Physical.entryWidth p w) ≤ k) (x : Physical.Label p w d)
    (ψ : State (Register p (size p w a q H k))) :
    let z : Physical.Entry p w := .inr m₀
    let y := Physical.HistoryGate.savePerm z response d i x
    gate h T (block (reply p w a q (Fin.castLE cap i) hk)) ψ
      (Physical.label cx q H k m₀ z y) = ψ (Physical.label cx q H k m₀ z x) := by
  intro z y
  let v := Control.visible _ _ d x
  let src := Source.Translate.reorder p w v.2.1
  let tab := fun l => Physical.rowBank cx q v.2.2 ((Physical.tableIndex q a _).symm l)
  have ok := mounted_pull h T src.1 src.2 (fun _ => decide (v.1 ≠ m₀))
    (replyBits m₀ v.1) tab (replyFormat p w) (Fin.castLE cap i) (history m₀ H x) hk ψ
  have upd := update_history m₀ i cap x response _ _ (reply_exact m₀ v.1 w)
  dsimp only at upd ok
  rw [←upd] at ok
  have vis : Control.visible _ _ d y = v :=
    Physical.HistoryGate.save_visible z response d i x
  simp only [Physical.label,vis]
  exact ok

/-- The proof holds on every dirty history label and for any sparse
capacity. No cardinality of an oracle domain enters the operation. -/
theorem reply_atom (h : Tape p) (T : Table p) (cx : Address (Derive p) a)
    (q : ℕ) (m₀ : Field p) (i : Fin d) (cap : d ≤ H)
    (hk : aux (Physical.entryWidth p w) ≤ k) :
    let z : Physical.Entry p w := .inr m₀
    Routed.Atom (w:=Source.Translate.width p w + Physical.extra p w a q H k)
      (Physical.layout cx q H k m₀ z cap) h T
      (fun l => Physical.cost p w d l ≤ q+2) (fun l => Physical.cost p w d l ≤ q+2)
      (Pulse.saveAt z response i.val d) (reply p w a q (Fin.castLE cap i) hk) := by
  intro z
  rw [pulse_save]
  refine Record.perm_columns (Physical.layout cx q H k m₀ z cap)
    (fun l => Physical.cost p w d l ≤ q+2) (Physical.HistoryGate.savePerm z response d i)
    ?_ (gate h T (block (reply p w a q (Fin.castLE cap i) hk)))
    (Physical.label cx q H k m₀ z) rfl (reply_pull h T cx q m₀ i cap hk)
  intro x hx
  unfold Physical.cost SparseDB.recordWeight
  rw [Function.comp_apply,Physical.HistoryGate.save_visible]
  exact hx

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord
