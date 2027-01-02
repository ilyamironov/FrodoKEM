import BitSparseLayout
import RouteRead
import RouteEmbedRun
import UniformAdjoint

/-! # A staged G₂ operation at arbitrary adaptive history depth

The measured read acts while the reply register and every saved outcome
are spectators. The packed input can be entangled across these slices.
Only the number of seed entries is bounded. The final theorem separates
the price and correctness of converting the controller's data layout to
the staged layout from the actual query circuit.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Read
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a : ℕ}

section Slice
open Control
variable {M I Y : Type} [Fintype I] [Fintype M] [Fintype Y]

def plug : (d : ℕ) → Space (M × I) Y d → I → Space (M × I) Y d :=
  Nat.rec (motive := fun d => Space (M × I) Y d → I → Space (M × I) Y d)
    (fun x i => (x.1,i)) (fun _ g x i => (x.1,g x.2 i))

theorem plug_visible (x : Space (M × I) Y d) (i : I) :
    visible _ _ d (plug d x i) = ((visible _ _ d x).1,i) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih x.2

theorem plug_history (z : Y) (x : Space (M × I) Y d) (i : I) (j : ℕ) :
    history z d (plug d x i) j = history z d x j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih x.2 j

theorem action (x : Space (M × I) Y d) (U : Unitary I) (v : State (Space (M × I) Y d)) :
    liftGate Y (act (fun _ : M => U)) d v x =
      U (WithLp.toLp 2 fun i => v (plug d x i)) (visible _ _ d x).2 := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih x.2 (Control.row v x.1)
end Slice

abbrev tail (p : Profile) (w H k : ℕ) := 8*p.secBytes + H*entryWidth p w + k

abbrev wires (p : Profile) (w a q H k : ℕ) := Measured.width p w a q + tail p w H k

def extras (H k : ℕ) (x : Label p w d) : Bits (tail p w H k+1) :=
  concat (concat (concat (bytes _ (Control.visible _ _ d x).1,records (emptyEntry p w) H x),
    fun _ => false),fun _ => false)

theorem extras_plug (H k : ℕ) (x : Label p w d)
    (i : Source.Wires p w × DB (Derive p) (Seed p)) :
    extras H k (plug d x i) = extras H k x := by
  have recs : records (emptyEntry p w) H (plug d x i) = records (emptyEntry p w) H x := by
    funext j
    simp only [records,plug_history]
  simp only [extras,plug_visible,recs]

def rest (n H k : ℕ) (x : Label p w d) :=
  Measured.side n (Function.Embedding.refl _) (extras H k x)

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (cx : Address (Derive p) a) (q H k : ℕ) (le : d ≤ H)

def layout (w : ℕ) : Layout (Physical.cost p w d) (q+2) (Register p (wires p w a q H k+1)) where
  label x := Placement.put (Measured.first _ (tail p w H k+1))
    (rest _ H k x) ((Measured.layout q cx w).label (Control.visible _ _ d x).2)
  faithful := by
    intro x y hx hy eq
    obtain ⟨saved,base⟩ := Measured.split_side (Function.Embedding.refl _) eq
    have same := (Measured.layout q cx w).faithful _ _ hx hy base
    change extras H k x = extras H k y at saved
    simp only [extras,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at saved
    exact join_records (emptyEntry p w) _ x y (Prod.ext
      ((bytes _).injective saved.1.1.1) same)
      (records_eq (emptyEntry p w) le x y saved.1.1.2)

def code (p : Profile) (w a q H k : ℕ) : Routed.Ops p (wires p w a q H k) :=
  Placement.lift (Measured.first _ (tail p w H k+1)) (Measured.program p w a q)

def meaning (h : Tape p) (w d : ℕ) : Unitary (Label p w d) :=
  Control.liftGate (Entry p w)
    (act (fun _ : Field p => Frame.gRead (Measured.sourcePort h w))) d

theorem support (h : Tape p) (w d : ℕ) :
    SparseDB.Band (Physical.cost p w d) (meaning h w d) 1 :=
  SparseDB.lift_band _ (SparseDB.multiplex (fun _ => SparseDB.read_band _)) d

variable (h : Tape p) (T : Table p)

theorem run (v : State (Label p w d)) (hv : SparseDB.Within (Physical.cost p w d) q v) :
    let E := layout cx q H k le w
    gate h T (block (code p w a q H k)) (E.pack v) = E.pack (meaning h w d v) := by
  intro E
  have hv₂ : SparseDB.Within (Physical.cost p w d) (q+2) v := fun i hi => hv i (by omega)
  refine Routed.pack_eq E ((support h w d).go q v hv) ?_ ?_
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact E.norm hv₂
  intro x hx
  let f := Measured.first (Measured.width p w a q) (tail p w H k+1)
  let r := rest (Measured.width p w a q) H k x
  let u : State (Source.Wires p w × DB (Derive p) (Seed p)) :=
    WithLp.toLp 2 (fun i => v (plug d x i))
  let s : State (Register p (Measured.width p w a q)) :=
    WithLp.toLp 2 (fun i => E.pack v (Placement.put f r i))
  let b := (Control.visible _ _ d x).2
  have agree (i : Source.Wires p w × DB (Derive p) (Seed p)) (hi : SparseDB.weight i ≤ q+2) :
      s ((Measured.layout q cx w).label i) = u i := by
    have small : Physical.cost p w d (plug d x i) ≤ q+2 := by
      unfold Physical.cost SparseDB.recordWeight
      rw [Function.comp_apply,plug_visible]
      exact hi
    have pos := E.at_label hv₂ (plug d x i) small
    simp only [E,layout,plug_visible,rest] at pos
    erw [extras_plug H k x i] at pos
    exact pos
  have go := Placement.along h T f r (Measured.program p w a q) s (E.pack v) (fun _ => rfl)
    ((Measured.layout q cx w).label b)
  rw [meaning,action]
  refine go.trans ?_
  exact Measured.local_read h T q cx (Measured.first _ _) (Measured.side _ (Measured.preserve p w))
    u s agree b.1 b.2 hx

theorem parsed (v : State (Label p w d)) (hv : SparseDB.Within (Physical.cost p w d) q v) :
    let E := layout cx q H k le w
    let script := parse (wires p w a q H k) (Placement.tokens (code p w a q H k))
    gate h T script.boot (E.pack v) = E.pack (meaning h w d v) ∧
    SparseDB.Within (Physical.cost p w d) (q+1) (meaning h w d v) := by
  dsimp only
  rw [Placement.parsed]
  exact ⟨run cx q H k le h T v hv,(support h w d).go q v hv⟩

open private packing linear_extension from UniformBasis

/-- A layout converter must be correct on the single extra output
entry as well as the inputs. It can then be reversed, without an oracle
or basis-state promise, even for entangled input histories. -/
theorem route (E : Layout (Physical.cost p w d) q (Register p (wires p w a q H k+1)))
    (pre : Routed.Ops p (wires p w a q H k))
    (stage : ∀ x, Physical.cost p w d x ≤ q+1 →
      gate h T (block pre) (E.pack (EuclideanSpace.single x 1)) =
        (layout cx q H k le w).pack (EuclideanSpace.single x 1)) :
    Routed.Atom E h T (fun x => Physical.cost p w d x ≤ q)
      (fun x => Physical.cost p w d x ≤ q+1) (meaning h w d)
      (pre ++ code p w a q H k ++ daggerBlock pre) := by
  let L := layout cx q H k le w
  have transport (u : State (Label p w d)) (hu : SparseDB.Within (Physical.cost p w d) (q+1) u) :
      gate h T (block pre) (E.pack u) = L.pack u := by
    exact linear_extension (w:=Physical.cost p w d) (B:=q+1)
      ((gate h T (block pre)).toLinearEquiv.toLinearMap.comp (packing E))
      (packing L) stage u hu
  intro x hx
  let u : State (Label p w d) := EuclideanSpace.single x 1
  have inB : SparseDB.Within (Physical.cost p w d) q u := by
    intro y hy
    have ne : y ≠ x := fun e => by subst y; omega
    simp [u,ne]
  have outB := (support h w d).go q u inB
  refine ⟨?_,fun i hi => Nat.le_of_not_gt fun bad => hi (outB i bad)⟩
  rw [HeaderGate.concat_gate,HeaderGate.concat_gate,dagger_run,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    transport u (fun i hi => inB i (by omega)),run cx q H k le h T u inB,
    ← transport _ outB,LinearIsometryEquiv.symm_apply_apply]

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Read
