import WidePortTurnRun
import WidePortHeldCost

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (w q k : ℕ) (le : d ≤ 2*q) (c : Coins p b) (T : Table p)
def ask : Shared.Circuit p (Full.Target p (Held.span p w q k)) :=
  .seq (.fixed (turnGate p w q k)) (.seq (Full.compile c (Held.middle p w q k)) (.fixed (turnGate p w q k).symm))

theorem query (ok : BitRecord.Select.Aligned cx) (x : Label p w d)
    (hx : Physical.cost p w d x ≤ cap q+1)
    (v : State (Label p w d)) (t : State (Full.Target p (Held.span p w q k)))
    (ht : ∀ y, Physical.cost p w d y ≤ cap q+2 → t ((layout cx w q k le).label y) = v y) :
    (ask w q k c).run T t ((layout cx w q k le).label x) =
      Read.meaning (PrivateCoins.eval c) w d v x := by
  let s : State (Register p (Held.span p w q k)) :=
    WithLp.toLp 2 fun i => turnGate p w q k t (Wide.store i)
  let x' := Hold.atFrame (H:=2*q) (cap q) cx (spare p w k) x
  let V := (Full.compile c (Held.middle p w q k)).run T
  have off := fits cx w q k le ok x ((turnGate p w q k).symm (V (turnGate p w q k t)))
  rw [LinearIsometryEquiv.apply_symm_apply] at off
  refine off.symm.trans ?_
  refine (Full.along c T (Held.middle p w q k) s (turnGate p w q k t) (fun _ => rfl) x').trans ?_
  exact Hold.at_frame (PrivateCoins.eval c) T (cap q) cx (spare p w k) x hx v s
    (fun y hy => (fits cx w q k le ok y t).trans (ht y hy))

def plan (s : Step p w d) : Shared.Circuit p (Full.Target p (Held.span p w q k)) :=
  let C := Full.compile c (commands q (room p w q k) le s.commands)
  if s.query then .seq C (ask w q k c) else C

theorem scalar (ok : BitRecord.Select.Aligned cx) (s : Step p w d)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q + 1) :
    let E := layout cx w q k le
    (plan w q k le c s).run T (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y := by
  intro E
  let L := enlarged cx w q (reserveSize p w q k) le
  let v := Placement.total T (emptyEntry p w) s.commands (EuclideanSpace.single x 1)
  obtain ⟨a,b⟩ := BitSparse.atom q (room p w q k) le cx (PrivateCoins.eval c) T s.commands (cap q+1) x hx
  have hv : SparseDB.Within (Physical.cost p w d) (cap q+2) v := by
    intro i hi
    by_contra ne
    exact (Nat.not_le_of_gt hi) ((b i ne).trans (by omega))
  let C := Full.compile c (commands q (room p w q k) le s.commands)
  let t := C.run T (E.pack (EuclideanSpace.single x 1))
  have ht (j : Label p w d) (hj : Physical.cost p w d j ≤ cap q+2) : t (E.label j) = v j := by
    let F := frame cx w q (reserveSize p w q k) le
    have eq := Full.along c T (commands q (room p w q k) le s.commands)
      (F.pack (EuclideanSpace.single x 1)) (E.pack (EuclideanSpace.single x 1))
      (Extend.lift_at Wide.injective F _) (F.label j)
    erw [a] at eq
    exact eq.trans (L.at_label hv j hj)
  unfold plan meaning
  cases s.query
  · exact ht y (hy.trans (Nat.le_succ _))
  · exact query cx w q k le c T ok y hy v t ht

theorem adjoint (ok : BitRecord.Select.Aligned cx) (s : Step p w d)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ cap q + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ cap q + 1) :
    let E := layout cx w q k le
    (plan w q k le c s).inverse.run T (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      (meaning w (PrivateCoins.eval c) T s).symm (EuclideanSpace.single x 1) y := by
  intro E
  have eq := scalar cx w q k le c T ok s y hy x hx
  change (plan w q k le c s).run T (E.pack (EuclideanSpace.single y 1)) (E.label x) = _ at eq
  rw [E.single] at eq
  change ((plan w q k le c s).run T).symm _ _ = _
  rw [E.single,inverse_entry,inverse_entry,eq]


/-- An unconditional toggle and a CNOT are needed exactly when the
disabled-address constant is high. All bits receive one Toffoli. -/
def line (e x v old : Bool) : Bool × ℕ :=
  if v then (((!old) ^^ e) ^^ (e && x),3) else (old ^^ (e && x),1)

theorem line_ok (e x v old : Bool) :
    (line e x v old).1 = (old ^^ (v ^^ (e && (x ^^ v)))) ∧ (line e x v old).2 ≤ 3 := by
  cases e <;> cases x <;> cases v <;> cases old <;> decide

def fixedCost (seed field key : ℕ) := 3*(2*seed+field)+6+3*key
def cost (p : Profile) := 3*(2*s p+f p)+6+
  ∑ i : Fin (key p), (line false false (Physical.address p (offKey p) i) false).2

theorem panel_price (p : Profile) (a : Bits (addr p)) (v : Bits (key p)) :
    (fun i => (line (active p a) (a (src p i)) (Physical.address p (offKey p) i) (v i)).1) =
       mask (material p a) v ∧
    cost p ≤ fixedCost (8*p.seedSEBytes) (8*p.secBytes) (8*p.secBytes+(8*p.secBytes+8*p.saltBytes)) := by
  refine ⟨funext fun i => (line_ok _ _ _ _).1,?_⟩
  unfold cost fixedCost s Source.Translate.spill f
  rw [Nat.mul_comm p.secBytes]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin (key p), 3 := Finset.sum_le_sum fun i _ =>
        (line_ok false false (Physical.address p (offKey p) i) false).2
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]; rfl

def charge (s : Step p w d) :=
  Full.bill c (commands q (room p w q k) le s.commands) +
    if s.query then 2*cost p + Full.bill c (Held.middle p w q k) else 0

def sizeBound (seed field salt row addr work clock actions : ℕ) (query : Bool) :=
  actions * actionCost seed field salt row addr work +
    if query then Held.moves clock seed field salt else 0

theorem priced (s : Step p w d) (tariff : ℕ) :
    let seed := 8*p.seedSEBytes
    let field := 8*p.secBytes
    let addr := bits p
    let hw := portBits seed field (rowBits p) addr
    let l := sizeBound seed field (8*p.saltBytes) (rowBits p) addr w q s.commands.length s.query
    let C := plan w q k le c s
    C.inverse.queries = C.queries ∧ C.queries ≤ l ∧
      charge w q k le c s + C.queries*tariff ≤
        l*(Full.rate hw addr seed b + tariff) + 2 +
          (if s.query then 2*(fixedCost seed field (field+(field+8*p.saltBytes))) else 0) := by
  intro seed field addr hw l C
  have eq : hw = portWidth p := (port_bits p).symm
  have len := (BitSparse.price q (room p w q k) le s.commands 0).1
  rw [action_cost] at len
  obtain ⟨hc,ht⟩ := Full.priced c (commands q (room p w q k) le s.commands) tariff
  obtain ⟨ac,atw⟩ := Full.priced c (Held.middle p w q k) tariff
  have ml := Held.middle_cost p w q k
  have lc := (panel_price p (fun _ => false) (fun _ => false)).2
  have blue := ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (Full.rate (portWidth p) addr seed b + tariff) len) 1)
  have green := atw.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (Full.rate (portWidth p) addr seed b + tariff) ml) 1)
  rw [eq]
  refine ⟨rfl,?_⟩
  unfold C l plan charge sizeBound
  cases s.query
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact ⟨hc.trans len,blue.trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _)⟩
  · simp only [ite_true]
    have calls : (ask w q k c).queries = (Full.compile c (Held.middle p w q k)).queries := by
      change 0 + ((Full.compile c (Held.middle p w q k)).queries + 0) = _
      simp
    have seq (U V : Shared.Circuit p (Full.Target p (Held.span p w q k))) :
        (Shared.Circuit.seq U V).queries = U.queries + V.queries := rfl
    rw [seq,calls]
    refine ⟨Nat.add_le_add (hc.trans len) (ac.trans ml),?_⟩
    rw [Nat.add_mul,Nat.add_mul]
    dsimp only [seed,field,addr] at *
    omega

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
