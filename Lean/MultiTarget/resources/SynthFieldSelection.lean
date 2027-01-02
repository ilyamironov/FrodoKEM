import SynthFieldPiece

/-! Saving the result of a selection scan. The operand is one selected
word, never an enumeration of possible derive keys. Blank rows, arbitrary
old record contents and an out-of-range time are all covered. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Observation Source.Adaptive.Readout
open Physical Coherent
open BitSparse.Packed (reserveSize)
variable {p : Profile} {w n q d k l u c H : ℕ}

theorem save_local {I Y : Type} [Fintype I] [Fintype Y] (wt : I → ℕ) (z : Y)
    (f g : I → Y) (j : ℕ) (x : Control.Space I Y d)
    (he : f (Control.visible _ _ d x) = g (Control.visible _ _ d x)) :
    (Move.save wt z f j d).pull x = (Move.save wt z g j d).pull x := by
  induction d generalizing j with
  | zero => cases j <;> rfl
  | succ d ih =>
    cases j with
    | zero =>
      exact congrArg (fun t => (Equiv.swap z t x.1,x.2)) he
    | succ j => exact Prod.ext rfl (ih j x.2 he)

def constant (p : Profile) (w : ℕ) (e : Entry p w) :
    BitRecord.Format (8*p.secBytes) (entryWidth p w) :=
  BitRecord.lit (Record.Sparse.entry (emptyEntry p w) e)

theorem selection_wires (a : Option (Derive p)) (w : ℕ) :
    constant p w (.inl (.inr a)) = BitRecord.lit
      (BitRecord.render (BitRecord.selectionFormat (Classical.arbitrary (Field p)) w)
        (BitRecord.selectedBits a)) := by
  rw [BitRecord.selection_exact]
  rfl

def write (p : Profile) (w n q : ℕ) (le : d ≤ H) (j : ℕ) (e : Entry p w)
    (hk : need p w ≤ k) : List (Op p (BitRecord.size p w n q H k)) :=
  if hi : j < d then
    BitRecord.mounted p (Source.Translate.width p w) (tableWidth p n q)
      (constant p w e) (Fin.castLE le ⟨j,hi⟩) hk
  else []

def selectionPlan (p : Profile) (w q k : ℕ) (hk : need p w ≤ k) (le : d ≤ 2*q) (j : ℕ)
    (a : Option (Derive p)) : Plan p (wires p w q k) where
  ops := write p w (addressWidth p) (2*(q+q)) le j (.inl (.inr a)) (room q hk)
  clear := by
    unfold write
    split
    · exact local_lift _ _
    · intro g hg; cases hg

theorem selection_bound (p : Profile) (w q k : ℕ) (hk : need p w ≤ k) (le : d ≤ 2*q)
    (j : ℕ) (a : Option (Derive p)) (fee : ℕ) :
    let xs := Wide.emit (selectionPlan p w q k hk le j a).ops
    let g := BitRecord.gateBound (entryWidth p w)
    xs.length ≤ (17*portWidth p+15)*g ∧ blockPhysical fee xs ≤ 4*(g+1) := by
  apply Plan.bound
  simp only [selectionPlan,write]
  split
  · exact BitRecord.resources ..
  · simp [blockPhysical]

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "b₀" => Classical.arbitrary (Field p)
abbrev baseWeight (p : Profile) [LinearOrder (Derive p)] (w : ℕ) :=
  SparseDB.right (Y:=Field p)
    (SparseDB.weight (X:=Derive p) (R:=Seed p) (Z:=Source.Wires p w))

theorem written (h : Tape p) (T : Table p) (cx : Address (Derive p) n)
    (q : ℕ) (e : Entry p w) (i : Fin d) (le : d ≤ H) (hk : need p w ≤ k)
    (x : Label p w d) (ψ : State (Register p (BitRecord.size p w n q H k))) :
    let z := emptyEntry p w
    let y := HistoryGate.savePerm z (fun _ => e) d i x
    gate h T (block (write p w n q le i.val e hk)) ψ
      (Physical.label cx q H k b₀ z y) = ψ (Physical.label cx q H k b₀ z x) := by
  intro z y
  let v := Control.visible _ _ d x
  let src := Source.Translate.reorder p w v.2.1
  let tab := fun l => rowBank cx q v.2.2 ((tableIndex q n _).symm l)
  have ok := BitRecord.mounted_pull h T src.1 src.2 (fun _ => decide (v.1 ≠ b₀))
    (BitRecord.replyBits b₀ v.1) tab (constant p w e) (Fin.castLE le i)
    (BitRecord.history b₀ H x) hk ψ
  have upd := BitRecord.update_history b₀ i le x (fun _ => e) (constant p w e)
    (BitRecord.replyBits b₀ v.1) rfl
  dsimp only at upd ok
  rw [←upd] at ok
  have vis : Control.visible _ _ d y = v := HistoryGate.save_visible z (fun _ => e) d i x
  rw [write,dite_eq_left i.isLt]
  simp only [Physical.label,vis]
  exact ok

theorem write_label (h : Tape p) (T : Table p) (cx : Address (Derive p) n)
    (q : ℕ) (x : Label p w d) (le : d ≤ H) (j : ℕ) (e : Entry p w)
    (hk : need p w ≤ k) (ψ : State (Register p (BitRecord.size p w n q H k))) :
    let z := emptyEntry p w
    let m := Move.save (baseWeight p w) z (fun _ => e) j d
    gate h T (block (write p w n q le j e hk)) ψ (Physical.label cx q H k b₀ z x) =
      ψ (Physical.label cx q H k b₀ z (m.pull x)) := by
  intro z m
  by_cases hi : j < d
  · let i : Fin d := ⟨j,hi⟩
    have he : m.pull x = (HistoryGate.savePerm z (fun _ => e) d i).symm x :=
      save_pull (baseWeight p w) z (fun _ => e) i x
    rw [he]
    have out := written h T cx q e i le hk
      ((HistoryGate.savePerm z (fun _ => e) d i).symm x) ψ
    dsimp only at out
    rw [Equiv.apply_symm_apply] at out
    exact out
  · have he : m.pull x = x := save_off (baseWeight p w) z (fun _ => e) j (by omega) x
    rw [he,write,dite_eq_right hi]
    rfl

variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ)
    (hk : need p w ≤ k) (le : d ≤ 2*q) (j : ℕ) (a : Option (Derive p))
    (T : Table p) (s : State (Coherent.Space p w q k l)) (x : Label p w d)

theorem selection_pull :
    let E := Wide.Common.layout cx w q (reserveSize p w q k) l le
    let m := Move.save (baseWeight p w) (emptyEntry p w) (fun _ => .inl (.inr a)) j d
    ((selectionPlan p w q k hk le j a).circuit l).run T s (E.label x) =
      s (E.label (m.pull x)) := by
  intro E m
  let L := BitSparse.frame cx w q (reserveSize p w q k) le
  let A := selectionPlan p w q k hk le j a
  change (A.circuit l).run T s (Wide.Common.embed l (L.label x)) = _
  rw [Plan.along A l (fun _ => b₀)]
  exact write_label _ T cx _ x le j (.inl (.inr a)) (room q hk) _

theorem selection_at (f : Base p w → Option (Derive p))
    (ha : a = f (Control.visible _ _ d x)) :
    let E := Wide.Common.layout cx w q (reserveSize p w q k) l le
    let m := Move.save (baseWeight p w) (emptyEntry p w) (fun v => .inl (.inr (f v))) j d
    ((selectionPlan p w q k hk le j a).circuit l).run T s (E.label x) =
      s (E.label (m.pull x)) := by
  intro E m
  have out := selection_pull cx w q k l hk le j a T s x
  dsimp only at out
  rw [save_local (baseWeight p w) (emptyEntry p w) (fun _ => .inl (.inr a))
    (fun v => .inl (.inr (f v))) j x (by rw [ha])] at out
  exact out

end
end Frodo.Security.SeedOnly.UniformGate.SynthField
