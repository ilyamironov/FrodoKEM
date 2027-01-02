import SynthFieldWire
import CoherentFields

/-! Lifting local reply instructions to the physical sparse labels.
Both equalities are row identities for arbitrary states, with no support
restriction on the visible value, history rows, or number of table cells. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Physical Coherent
variable {p : Profile} {w n q d k a H : ℕ}

section Moves
variable {I Y : Type} [Fintype I] [Fintype Y] {wt : I → ℕ} {U : Unitary I}

theorem history_visible (m : Move wt U) (x : Control.Space I Y d) :
    Control.visible I Y d ((Move.history Y m d).pull x) =
      m.pull (Control.visible I Y d x) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih x.2

theorem history_fixed (m : Move wt U) (z : Y) (x : Control.Space I Y d) (i : ℕ) :
    Physical.history z d ((Move.history Y m d).pull x) i = Physical.history z d x i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih x.2 i

theorem save_pull (wt : I → ℕ) (z : Y) (f : I → Y) (i : Fin d) (x : Control.Space I Y d) :
    (Move.save wt z f i.val d).pull x = (HistoryGate.savePerm z f d i).symm x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    revert x
    refine Fin.cases ?_ ?_ i
    · intro x; rfl
    intro j x
    exact Prod.ext rfl (ih j x.2)

theorem save_off (wt : I → ℕ) (z : Y) (f : I → Y) (i : ℕ) (hi : d ≤ i)
    (x : Control.Space I Y d) :
    (Move.save wt z f i d).pull x = x := by
  induction d generalizing i with
  | zero => cases i <;> rfl
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i => exact Prod.ext rfl (ih i (by omega) x.2)

theorem swap_value {M : Type} [Fintype M] [inst : DecidableEq M] (wt : I → ℕ)
    (r s : M) (x : M × I) :
    (Coherent.swapValue wt r s).pull x = (Equiv.swap r s x.1,x.2) := by
  have eq : Classical.typeDecidableEq M = inst := Subsingleton.elim _ _
  change ((@Equiv.swap M (Classical.typeDecidableEq M) r s) x.1,x.2) = _
  rw [eq]

end Moves

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem form (cx : Address (Derive p) a) (q H k : ℕ) (b : Field p) (z : Entry p w)
    (x : Label p w d) :
    let v := Control.visible _ _ d x
    let src := Source.Translate.reorder p w v.2.1
    let tab := fun l => rowBank cx q v.2.2 ((tableIndex q a _).symm l)
    Physical.label cx q H k b z x =
      place src.1 src.2 (stamp b v.1) tab (Physical.records z H x) k := by
  simp only [place,stamp,Equiv.symm_apply_apply]
  rfl

def transfer (p : Profile) (w a q H : ℕ)
    (f : BitRecord.Format (Source.Translate.width p w) (1+8*p.secBytes))
    (hk : BitRecord.aux (1+8*p.secBytes) ≤ k) : List (Op p (BitRecord.size p w a q H k)) :=
  gates p (tableWidth p a q) (H*entryWidth p w) f hk

theorem transfer_label (h : Tape p) (T : Table p) (cx : Address (Derive p) a)
    (q H : ℕ) (b y r s : Field p) (eq : Equiv.swap r s = Equiv.swap b y)
    (z : Entry p w) (x : Label p w d)
    (f : BitRecord.Format (Source.Translate.width p w) (1+8*p.secBytes))
    (hf : BitRecord.render f (Source.Translate.reorder p w (Control.visible _ _ d x).2.1).2 =
      stamp b y) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k)
    (ψ : State (Register p (BitRecord.size p w a q H k))) :
    gate h T (block (transfer p w a q H f hk)) ψ (Physical.label cx q H k b z x) =
      ψ (Physical.label cx q H k b z ((Coherent.swapped w d r s).pull x)) := by
  let v := Control.visible _ _ d x
  have hv : Control.visible _ _ d ((Coherent.swapped w d r s).pull x) = (Equiv.swap b y v.1,v.2) := by
    unfold Coherent.swapped
    rw [history_visible,←eq,swap_value]
  have hr : Physical.records z H ((Coherent.swapped w d r s).pull x) = Physical.records z H x := by
    funext i
    simp only [Physical.records,Coherent.swapped,history_fixed]
  rw [form,form,hv,hr]
  exact field_pull h T _ _ b y v.1 _ _ f hf hk ψ

def record (p : Profile) (w a q : ℕ) (cap : d ≤ H) (j : ℕ)
    (hk : BitRecord.aux (entryWidth p w) ≤ k) : List (Op p (BitRecord.size p w a q H k)) :=
  if hi : j < d then BitRecord.reply p w a q (Fin.castLE cap ⟨j,hi⟩) hk else []

theorem record_label (h : Tape p) (T : Table p) (cx : Address (Derive p) a)
    (q : ℕ) (b : Field p) (x : Label p w d) (cap : d ≤ H) (j : ℕ)
    (hk : BitRecord.aux (entryWidth p w) ≤ k)
    (ψ : State (Register p (BitRecord.size p w a q H k))) :
    let z : Entry p w := .inr b
    let m := Move.save (SparseDB.right (Y:=Field p)
      (SparseDB.weight (X:=Derive p) (R:=Seed p) (Z:=Source.Wires p w))) z
      BitRecord.response j d
    gate h T (block (record p w a q cap j hk)) ψ (Physical.label cx q H k b z x) =
      ψ (Physical.label cx q H k b z (m.pull x)) := by
  intro z m
  unfold record
  split
  next hi =>
    let i : Fin d := ⟨j,hi⟩
    have he : m.pull x = (HistoryGate.savePerm z BitRecord.response d i).symm x :=
      save_pull _ z BitRecord.response i x
    rw [he]
    have out := BitRecord.reply_pull h T cx q b i cap hk
      ((HistoryGate.savePerm z BitRecord.response d i).symm x) ψ
    dsimp only at out
    rw [Equiv.apply_symm_apply] at out
    exact out
  next hi =>
    have he : m.pull x = x := save_off _ z BitRecord.response j (by omega) x
    rw [he]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.SynthField
