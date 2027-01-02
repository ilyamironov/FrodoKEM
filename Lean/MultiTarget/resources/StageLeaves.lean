import PulseLeaves
import RouteEmbedAction

/-! Realize source work gates and measurements, and saves of constants,
inside the fetched-oracle frame. All amplitude equalities hold even on
dirty history rows. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical Physical.HeaderGate Routed.Joint Routed.Joint.Switch
open QuantumSparseStorage.SlotGates
local notation "exec" => Structural.Control.chain

def offsetWires (a n : ℕ) : Fin n ↪ Fin (a+n) :=
  ⟨Fin.natAdd a, by intro i j h; simpa using h⟩

theorem front_loaded {a : ℕ} (s : Bits a) (x : Register p (n+1)) :
    Placement.put (offsetWires a (n+1)) (concat (s,fun _ => false)) x =
      Fetch.view p a n (s,x) := by
  apply Placement.put_eq
  · rfl
  · intro i; exact (Physical.Suffix.high s x.2 i).symm
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j _
      exact (Physical.Suffix.low _ _ j).trans (Physical.Suffix.low s x.2 j).symm
    · intro j off; exact (off j rfl).elim

theorem prefix_along (h : Tape p) (T : Table p)
    (U : Unitary (Physical.Label p w (2*q)))
    (xs : List (Local (Header p) (innerWidth p w q k+1)))
    (ok : Along (baseLayout p w q k le_rfl).label U (exec xs)) :
    Along (rawFrame h T w q k) U
      (exec (xs.map (Placement.wire (offsetWires (MatrixOracle.slots p) (innerWidth p w q k+1))))) := by
  let s := Fetch.saved (MatrixOracle.index p) h T
  let f := offsetWires (MatrixOracle.slots p) (innerWidth p w q k+1)
  let b := concat (s,fun _ : Fin (innerWidth p w q k+1) => false)
  have e : rawFrame h T w q k = Placement.put f b ∘ (baseLayout p w q k le_rfl).label := by
    funext x; exact (front_loaded s _).symm
  rw [e]
  exact Structural.Control.nest ok (widen f b xs)

def scratch (hk : entryWidth p w + 3 ≤ k) : Scratch (entryWidth p w) k :=
  ⟨Fin.castLE hk,by intro i j e; exact Fin.ext (congrArg (@Fin.val k) e)⟩

abbrev dbRows (p : Profile) (q : ℕ) := 2*(q+q)+Fintype.card (Derive p)

variable [NeZero u] (z : Packet p u c) (q d : ℕ) (hk : entryWidth p w + 3 ≤ k)

def gateCode (hk : entryWidth p w + 3 ≤ k) (g : Local (Source.Frame p) (w+1)) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ RoutedGate.bound p w ∧
      ∀ h T, Along (rawFrame h T w q k) (Switch.action z h T q (some (.gate g,d))) (exec gs)} := by
  let m := RoutedGate.shared p w (scratch hk)
  let j := CommandGate.bank p w (addressWidth p) (dbRows p q) (2*q) m
  let gs := Structural.Control.base j g
  refine ⟨gs.map (Placement.wire (offsetWires (MatrixOracle.slots p) _)),?_,fun h T => ?_⟩
  · rw [List.length_map]
    exact (Structural.Control.len_base j g).trans (by unfold RoutedGate.bound; omega)
  refine prefix_along h T _ gs ?_
  intro s t eq x
  let r := CommandGate.suffix (canonical p) (dbRows p q) (2*q) k (blank p) (empty p w) x
  let ψ : State (Source.Wires p w) := WithLp.toLp 2 fun y =>
    s (CommandGate.replace (2*q) x y)
  have ok := Structural.Control.base_ok h T j r (CommandGate.bank_clean m _ _ _ _) g
  have agrees (y : Source.Wires p w) : t (route r y) = ψ y := by
    dsimp only [r]
    rw [← CommandGate.route_label (canonical p) (dbRows p q) (blank p) (empty p w) (2*q) k x y]
    exact eq _
  have result := (ok ψ t agrees (Control.visible _ _ (2*q) x).2.1).trans
    (CommandGate.replace_along x (Source.localGate g) ψ s (fun _ => rfl) _).symm
  dsimp only [r] at result
  rw [← CommandGate.route_label (canonical p) (dbRows p q) (blank p) (empty p w) (2*q) k x,
    CommandGate.replace_self] at result
  exact result

include hk in
theorem gate_leaf (g : Local (Source.Frame p) (w+1)) :
    Leaf z q k (RoutedGate.bound p w) (some (.gate g,d)) :=
  ⟨(gateCode z q d hk g).val, (gateCode z q d hk g).property⟩

section
variable {I Y : Type} [Fintype I] [Fintype Y] (e : Y) (f : I → Y)

theorem save_at_eq (n : ℕ) (i : Fin n) :
    Pulse.saveAt e f i.val n = (HistoryGate.save f n i).eval e := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    intro j
    simp only [HistoryGate.save,Fin.cases_succ,Control.Structural.Inst.eval,
      Fin.val_succ,Pulse.saveAt,ih]
    rfl

theorem save_over (n d : ℕ) (h : n ≤ d) :
    Pulse.saveAt e f d n = LinearIsometryEquiv.refl ℂ _ := by
  induction n generalizing d with
  | zero => simp only [Pulse.saveAt]
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Pulse.saveAt,ih d (by omega)]
      ext s ⟨a,b⟩; rfl
end

theorem history_local (m : Scratch (entryWidth p w) k) (e : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin (2*q)) :
    ∀ g ∈ HistoryGate.stream (addressWidth p) (dbRows p q) m e out target i,
      ∃ l, g = Op.localGate l := by
  intro g h
  unfold HistoryGate.stream HistoryGate.circuit Placement.lift at h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,rfl⟩

attribute [local irreducible] HistoryGate.stream HistoryGate.savePerm Physical.label
def saveCode (hk : entryWidth p w + 3 ≤ k) (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ RoutedGate.bound p w ∧
      ∀ h T, Along (rawFrame h T w q k)
        (Pulse.saveAt (empty p w) (HistoryGate.observed out target) d (2*q)) (exec gs)} :=
  if hd : d < 2*q then by
    let i : Fin (2*q) := ⟨d,hd⟩
    let m := scratch hk
    let e := empty p w
    let vs := HistoryGate.stream (addressWidth p) (dbRows p q) m e out target i
    let gs := Switch.locals vs
    refine ⟨gs.map (Placement.wire (offsetWires (MatrixOracle.slots p) _)),?_,fun h T => ?_⟩
    · rw [List.length_map]
      refine (locals_le vs).trans ((HistoryGate.length_le _ _ _ _ _ _ _).trans ?_)
      unfold RoutedGate.bound
      omega
    refine prefix_along h T _ gs ?_
    rw [show d = i.val from rfl, save_at_eq,HistoryGate.save_eval]
    let f := HistoryGate.observed out target
    intro s t eq y
    obtain ⟨x,rfl⟩ := (HistoryGate.savePerm e f (2*q) i).surjective y
    have hg : gs.map Op.localGate = vs := locals_ok _ (history_local q _ _ _ _ _)
    rw [← Structural.Control.block_eq h T,hg]
    have res := HistoryGate.pull h T (canonical p) (dbRows p q) m (blank p) e out target i
      x (HistoryGate.savePerm e f (2*q) i x)
      (HistoryGate.save_visible e f _ i x) (HistoryGate.save_history e f _ i x)
      (fun j hj => HistoryGate.save_other e f _ i x j (fun he => hj (Fin.ext he))) t
    have pr : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (HistoryGate.savePerm e f (2*q) i)) s
        (HistoryGate.savePerm e f (2*q) i x) = s x :=
      congrArg (fun y => s y) ((HistoryGate.savePerm e f (2*q) i).symm_apply_apply x)
    exact (res.trans (eq x)).trans pr.symm
  else by
    refine ⟨[],Nat.zero_le _,fun h T => ?_⟩
    rw [save_over _ _ _ _ (Nat.le_of_not_gt hd)]
    exact fun _ _ eq => eq

include hk in
theorem save_leaf (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) :
    ∃ gs : List (Local (Header p) (rawWidth p w q k)), gs.length ≤ RoutedGate.bound p w ∧
      ∀ h T, Along (rawFrame h T w q k)
        (Pulse.saveAt (empty p w) (HistoryGate.observed out target) d (2*q)) (exec gs) :=
  ⟨(saveCode q d hk out target).val, (saveCode q d hk out target).property⟩

def constantCode (hk : entryWidth p w + 3 ≤ k) (v : Entry p w) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ RoutedGate.bound p w ∧
      ∀ h T, Along (rawFrame h T w q k)
        (Pulse.saveAt (empty p w) (fun _ => v) d (2*q)) (exec gs)} :=
  saveCode q d hk (fun _ => v) (Fin.natAdd (Source.Translate.spill p) (0 : Fin (w+1)))

include hk in
theorem constant_save (v : Entry p w) :
    ∃ gs : List (Local (Header p) (rawWidth p w q k)), gs.length ≤ RoutedGate.bound p w ∧
      ∀ h T, Along (rawFrame h T w q k)
        (Pulse.saveAt (empty p w) (fun _ => v) d (2*q)) (exec gs) :=
  ⟨(constantCode q d hk v).val, (constantCode q d hk v).property⟩

def observeCode (hk : entryWidth p w + 3 ≤ k) (i : Fin (w+1)) :
    {gs : List (Local (Header p) (rawWidth p w q k)) // gs.length ≤ RoutedGate.bound p w ∧
      ∀ h T, Along (rawFrame h T w q k) (Switch.action z h T q (some (.observe i,d))) (exec gs)} := by
  let out := fun b => (Sum.inl (Sum.inl (Source.blank p w b)) : Entry p w)
  let target := Fin.natAdd (Source.Translate.spill p) i
  have ho : HistoryGate.observed out target = fun x : Base p w => out (x.2.1.2.2.2 i) := by
    funext x
    simp only [HistoryGate.observed,target,Source.Translate.reorder,Source.Translate.extend,
      Equiv.trans_apply,Equiv.coe_fn_mk,Suffix.high]
    rfl
  let g := saveCode q d hk out target
  refine ⟨g.val,g.property.1,fun h T => ?_⟩
  have ok := g.property.2 h T
  exact Eq.mp (congrArg (fun f =>
    Along (rawFrame h T w q k) (Pulse.saveAt (empty p w) f d (2*q)) (exec g.val)) ho) ok

include hk in
theorem observe_leaf (i : Fin (w+1)) :
    Leaf z q k (RoutedGate.bound p w) (some (.observe i,d)) :=
  ⟨(observeCode z q d hk i).val, (observeCode z q d hk i).property⟩

end
end Frodo.Security.SeedOnly.UniformGate.Stage
