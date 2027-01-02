import DispatchAdaptiveBoard
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Routed.Joint Physical.HeaderGate
open QuantumChallengeCell RewindAmplify SparseDB
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
variable {u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical
open Structural.Control (chain nest)

def replace : {n : ℕ} → Label p w n → Base p w → Label p w n
  | 0, _, z => z
  | _+1, x, z => (x.1,replace x.2 z)

theorem vis_replace (x : Label p w n) (z : Base p w) :
    Control.visible _ _ n (replace x z) = z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.2

theorem replace_vis (x : Label p w n) : replace x (Control.visible _ _ n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih x.2)

theorem history_replace (x : Label p w n) (z : Base p w) (e : Entry p w) (i : ℕ) :
    history e n (replace x z) i = history e n x i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih x.2 i

theorem records_replace (x : Label p w n) (z : Base p w) (e : Entry p w) :
    records e n (replace x z) = records e n x := by
  funext i
  simp only [Physical.records]
  erw [history_replace x z e]

theorem replace_work (x : Label p w n) (U : Unitary (Base p w)) :
    Along (replace x) U (Control.liftGate (Entry p w) U n) := by
  induction n with
  | zero =>
    intro s t h
    have e : t = s := by ext i; exact h i
    subst t; exact fun _ => rfl
  | succ n ih =>
    intro s t h i
    exact ih x.2 s (Control.row t x.1) h i

def side (d : Bank p) (x : Label p w (2*q)) : Side p w q :=
  (d,(Control.visible _ _ (2*q) x).2.1.2.2.2, records (Stage.empty p w) _ x)

def path (x : Label p w (2*q)) (y : Base p 0) :=
  replace x (up (Control.visible _ _ (2*q) x).2.1.2.2.2 y)

theorem path_down (x : Label p w (2*q)) :
    path x (down (Control.visible _ _ (2*q) x)) = x := by
  rw [path,up_down,replace_vis]

theorem path_eq (h : Tape p) (T : Table p) (k : ℕ) (x : Label p w (2*q)) (y : Base p 0) :
    let d := Fetch.saved (MatrixOracle.index p) h T
    Switch.rawFrame h T w q k (path x y) = ((board d y).1,wide k (side d x) y) := by
  intro d
  unfold Switch.rawFrame baseLayout Physical.layout Physical.label path
  dsimp only
  erw [vis_replace,records_replace]
  rfl

def fixedLeafCode (w q k : ℕ) (hk : room p ≤ k) (F : BoardKey p) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ price p ∧
      ∀ h T, Along (Switch.rawFrame h T w q k) (Control.liftGate (Entry p w)
        (atom h T w (evalKey h F)) (2*q)) (chain gs)} := by
  let e := (boardWiring w q k hk).idx
  have ok := boardWire_eq w q k hk
  refine ⟨(gates F).map (Placement.wire e),?_,?_⟩
  · rw [List.length_map]
    exact Finset.le_sup (f:=fun G : BoardKey p => (gates G).length) (Finset.mem_univ F)
  intro h T s t eq x
  let d := Fetch.saved (MatrixOracle.index p) h T
  let y := down (Control.visible _ _ (2*q) x)
  let v : State (Base p 0) := WithLp.toLp 2 (fun j => s (path x j))
  have left := nest (f:=up (side d x).2.1) (g:=replace x)
    (atom_up (side d x).2.1 h T (evalKey h F)) (replace_work x _)
  let r := wide k (side d x) y
  have right := nest (f:=board d) (g:=Placement.put e r) (gates_ok F h T) (widen e r (gates F))
  have link : Placement.put e r ∘ board d = Switch.rawFrame h T w q k ∘ path x := by
    funext j
    exact (ok (side d x) y j).trans (path_eq h T k x j).symm
  rw [link] at right
  have a := right v t (fun j => eq (path x j)) y
  have b := left v s (fun j => rfl) y
  have hy : path x y = x := path_down x
  have hh : (replace x ∘ up (side d x).2.1) y = x := hy
  rw [hh] at b
  rw [Function.comp_apply,hy] at a
  exact a.trans b.symm

theorem fixed_leaf (w q k : ℕ) (hk : room p ≤ k) (F : BoardKey p) :
    ∃ gs : List (Local (Header p) (rawWidth p w q k)), gs.length ≤ price p ∧
      ∀ h T, Along (Switch.rawFrame h T w q k) (Control.liftGate (Entry p w)
        (atom h T w (evalKey h F)) (2*q)) (chain gs) := by
  let r := fixedLeafCode w q k hk F
  exact ⟨r.val,r.property⟩

def isFixed : Output p w u → Prop
  | some (.gate _,_) | some (.observe _,_) | some (.select _ _,_) | some (.saveReply,_) => False
  | _ => True

variable [NeZero u] (z : Packet p u c)
def choose (v : Output p w u) (h : Tape p) (T : Table p) : Atom p :=
  match v with
  | some (.expand,_) => .expand
  | some (.digest,_) => .digest
  | some (.launch,_) => .launch
  | some (.lanePre,_) => .lanePre
  | some (.lanePost,_) => .lanePost
  | some (.response j ct x,_) =>
    let V := Stage.context z h T
    .swap (Stage.blank p) (SeedOnly.response V.tables V.pk j ct.1 ct.2 x)
  | some (.restore r,_) => .swap r (Stage.blank p)
  | _ => .requestPre

def keyOf : Output p w u → BoardKey p
  | some (.expand,_) => .expand
  | some (.digest,_) => .digest
  | some (.launch,_) => .launch
  | some (.lanePre,_) => .lanePre
  | some (.lanePost,_) => .lanePost
  | some (.response j ct none,_) => .fallback ct (z.1.fallback j)
  | some (.response j ct (some x),_) => .derived ct (z.1.keys j) x.2.1
  | some (.restore r,_) => .restore r
  | _ => .requestPre

theorem keyOf_ok (v : Output p w u) (h : Tape p) (T : Table p) :
    evalKey h (keyOf z v) = choose z v h T := by
  rcases v with _|⟨a,r⟩
  · rfl
  · cases a with
    | response i ct x => cases x <;> rfl
    | _ => rfl

def realizeCode (w q k : ℕ) (hk : room p ≤ k) (v : Output p w u) (ok : isFixed v) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ price p ∧
      ∀ h T, Along (Switch.rawFrame h T w q k) (Switch.action z h T q v) (chain gs)} := by
  rcases v with _|⟨a,r⟩
  · exact ⟨[],Nat.zero_le _,fun _ _ _ _ eq => eq⟩
  let F := keyOf z (some (a,r))
  let res := fixedLeafCode w q k hk F
  refine ⟨res.val,res.property.1,fun h T => ?_⟩
  have proof := res.property.2 h T
  unfold F at proof
  rw [keyOf_ok z _ h T] at proof
  cases a <;> first | exact proof | contradiction

theorem realize (w q k : ℕ) (hk : room p ≤ k) (v : Output p w u) (ok : isFixed v) :
    Switch.Leaf z q k (price p) v := by
  let r := realizeCode z w q k hk v ok
  exact ⟨r.val,r.property⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
