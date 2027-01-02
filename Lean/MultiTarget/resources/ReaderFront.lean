import ReaderGuard
import ReaderLoad
import ReaderExpr

/-! The initial layer of both an adaptive guard and a readout.
All wire numbers use the same enumeration and frame as the stage. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire PrivateCoins Assembly
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 11000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w q d : ℕ} [NeZero u] [NeZero c]
  {U W C : ℕ → ℕ} [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]
  {k : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def compareHeader (f : Flag p) : Expr (Header p) :=
  Stage.headerBit id f

theorem row_plan (a : Figure5QuantumCPA.Addr p) (y : Field p) :
    plan p (LayerMount.src p w q) (Stage.rowExpr Sum.inl a y) =
    plan p Fin.val (Stage.rowExpr id a y) := by
  unfold Stage.rowExpr
  generalize Rank.ordered (Fin (p.secBytes*4)) = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [Stage.pairExpr,plan,ih]
    rfl

theorem match_plan (t : Stage.MatchKey p) :
    plan p (LayerMount.src p w q) (Stage.matchExpr Sum.inl t) =
    plan p Fin.val (Stage.matchExpr id t) := by
  cases t with
  | known b => rfl
  | digest pk d => exact row_plan (.inl pk) d

theorem private_plan (t : Stage.LoadKey p) :
    plan p (LayerMount.src p w q) (Stage.loadExpr Sum.inl t) =
    plan p Fin.val (Stage.loadExpr id t) := by
  cases t with
  | check k => exact match_plan k
  | derive pk d m s y =>
    simp only [Stage.loadExpr,Source.Adaptive.Readout.both,plan]
    rw [row_plan,row_plan]

theorem header_plan (x : Packet p u c) (f : Flag p) :
    plan p (LayerMount.src p w q) (Stage.prepareFormula x (Stage.blank p)
      (.inl (.inr (.inr (.inl f))))) =
    plan p (fun j => (LayerMount.spec p).port w q + Rank.position j) (compareHeader f) := by
  rw [Stage.prepareFormula,compareHeader,Stage.headerBit,Stage.headerBit,plan_disj,plan_disj]
  rfl

abbrev Located (p : Profile) (U C : ℕ → ℕ) (d : ℕ) :=
  Streaming.Formula.Item (packetInput p U C true) d (missing p)

def localItem {K : Type} [Fintype K] {h : ∀ n, Packet p (U n) (C n) → List ℕ → K}
    (t : Read (packetInput p U C true) d h)
    (expr : K → Expr (Fin (MatrixOracle.slots p))) : Located p U C d :=
  .bind t (fun key => .ofScan (fixedFormula p (src:=fun _ _ _ => Fin.val)
    (fun i => Counter.const i.val) (expr key)))

variable (a : Source.Family p U W) (sz : Sizes U C)

def frontWork (d : ℕ) : Counter (packetInput p U C true) d (fun n _ _ => W n) :=
  (Counter.unary a.widthGen 1).congr (fun _ _ _ _ => one_mul _)

def frontTicks (d : ℕ) : Counter (packetInput p U C true) d (fun n _ _ => a.uniform.time n) :=
  (Counter.unary a.boundGen 1).congr (fun _ _ _ _ => one_mul _)

def headerItem (z : Counter (packetInput p U C true) d k) : Located p U C d :=
  let base := (LayerMount.spec p).portAt (frontWork (C:=C) a d) (frontTicks a d)
  .bind (readValue (Flag p) z) (fun f => .ofScan (fixedFormula p (src:=fun n _ _ j =>
    (LayerMount.spec p).port (W n) (a.uniform.time n) + Rank.position j)
    (fun j => base.add (Counter.const (Rank.position j))) (compareHeader f)))

def portItem (z : Counter (packetInput p U C true) d k) : Located p U C d :=
  let u : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let c : Counter (packetInput p U C true) d (fun n _ _ => C n) :=
    (Counter.unary sz.caps 1).congr (fun _ _ _ _ => one_mul _)
  let A := (addressCount p sz d).mul (Counter.const (Fintype.card (Source.Adaptive.Readout.Data p)))
  let B := (u.mul c).mul (Counter.const (Fintype.card (Match p)))
  let D := Counter.const (input:=packetInput p U C true) (d:=d) (Fintype.card (Flag p))
  let y := z.sub A
  let j := y.sub B
  let i := j.sub D
  let wire := (Counter.const (MatrixOracle.slots p)).add
    ((Counter.const (Source.Translate.spill p)).add i)
  let flag := (LayerMount.spec p).flagAt (frontWork (C:=C) a d)
  let g := formulaGates p
  let off : Located p U C d := .bit g (Read.const false)
  .choose (Read.lt z A) (localItem (loadBank sz z) (Stage.loadExpr id))
    (.choose (Read.lt y B) (localItem (matchBank sz y) (Stage.matchExpr id))
      (.choose (Read.lt j D) (headerItem a j)
        (.choose (Read.lt i ((frontWork a d).add (Counter.const 1))) (.leaf g wire)
          (.lut g (Read.const (fun b _ _ => decide (b = false))) (.leaf g flag) off off))))

def frontItem (z : Counter (packetInput p U C true) d k) : Located p U C d :=
  let b := portCount a sz d
  let base := (LayerMount.spec p).recordsAt (frontWork (C:=C) a d) (frontTicks a d)
  .choose (Read.lt z b) (portItem a sz z)
    (.leaf (formulaGates p) (base.add (z.sub b)))

theorem port_value (z : Counter (packetInput p U C true) d k) (n : ℕ)
    (x : Packet p (U n) (C n)) (r : List ℕ) (i : PortBit p (W n) (U n) (C n))
    (h : k n x r = Rank.position i) :
    (portItem a sz z).val n x r = plan p (LayerMount.src p (W n) (a.uniform.time n))
      (Stage.prepareFormula x (Stage.blank p) (.inl i)) := by
  have left (e : Address p (U n) (C n) × Source.Adaptive.Readout.Data p) :
      Rank.position e < Fintype.card (Address p (U n) (C n)) *
          Fintype.card (Source.Adaptive.Readout.Data p) := by
    simpa only [Fintype.card_prod] using Rank.position_lt e
  have mid (e : Source.Adaptive.Readout.Slot (U n) (C n) × Match p) :
      Rank.position e < U n*C n*Fintype.card (Match p) := by
    simpa only [Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_prod,Fintype.card_fin] using Rank.position_lt e
  have second : Fintype.card (Source.Adaptive.Readout.Slot (U n) (C n) × Match p) = U n*C n*Fintype.card (Match p) := by
    simp only [Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_prod,Fintype.card_fin]
  simp only [portItem,localItem,headerItem,Streaming.Formula.Item.choose,
    Streaming.Formula.Item.bind,Streaming.Formula.Item.leaf,Streaming.Formula.Item.ofScan,h,
    decide_eq_true_eq]
  rcases i with e|e|f|j|v
  · rw [Rank.position_inl,ite_eq_left (left _),Stage.prepareFormula,private_plan,← load_number]
  all_goals
    rw [Rank.position_inr,Fintype.card_prod,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
  · rw [Rank.position_inl,ite_eq_left (mid _),Stage.prepareFormula,match_plan,← match_number]
  all_goals
    rw [Rank.position_inr,second,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
  · rw [Rank.position_inl,ite_eq_left (Rank.position_lt _),header_plan]
    rw [valueAt_pos]
  all_goals
    rw [Rank.position_inr,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
  · rw [Rank.position_inl,Rank.position_fin,ite_eq_left j.isLt]
    rfl
  · rw [Rank.position_inr,Fintype.card_fin,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    rfl

theorem front_value (z : Counter (packetInput p U C true) d k) (n : ℕ)
    (x : Packet p (U n) (C n)) (r : List ℕ)
    (i : Source.Adaptive.Readout.Input p (W n) (U n) (C n) (2*a.uniform.time n)) (h : k n x r = Rank.position i) :
    (frontItem a sz z).val n x r = plan p (LayerMount.src p (W n) (a.uniform.time n))
      (Stage.prepareFormula x (Stage.blank p) i) := by
  simp only [frontItem,Streaming.Formula.Item.choose,Streaming.Formula.Item.leaf,Streaming.Formula.Item.ofScan,h,
    decide_eq_true_eq]
  cases i with
  | inl j =>
    rw [Rank.position_inl,ite_eq_left (Rank.position_lt _)]
    exact port_value a sz z n x r j h
  | inr j =>
    rw [Rank.position_inr,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,Rank.position_fin]
    rfl

def inputCount (d : ℕ) : Counter (packetInput p U C true) d (fun n _ _ =>
    Fintype.card (Source.Adaptive.Readout.Input p (W n) (U n) (C n) (2*a.uniform.time n))) :=
  let entry := (Counter.const (Physical.entryWidth p 0)).add (frontWork (C:=C) a d)
  ((portCount a sz d).add (((Counter.const 2).mul (frontTicks a d)).mul entry)).congr (by
    intro n x r _
    rw [show Fintype.card (Source.Adaptive.Readout.Input p (W n) (U n) (C n) (2*a.uniform.time n)) =
      Fintype.card (PortBit p (W n) (U n) (C n)) + 2*a.uniform.time n * Physical.entryWidth p (W n)
        by simp only [Source.Adaptive.Readout.Input,Fintype.card_sum,Fintype.card_fin]]
    rw [show Physical.entryWidth p 0 + W n = Physical.entryWidth p (W n) by
      unfold Physical.entryWidth; omega])

def preparation : Preparation a C :=
  Streaming.Formula.Batch.ranged (inputCount a sz 5)
    (by
      intro n x r t i
      exact congrArg (t+·) (Rank.position_enum (A:=Source.Adaptive.Readout.Input p (W n) (U n) (C n) (2*a.uniform.time n)) i))
    (fun _ => frontItem a sz (Counter.reg ⟨1,by omega⟩))
    (by
      intro s src n x r _ i hi
      let J := Source.Adaptive.Readout.Input p (W n) (U n) (C n) (2*a.uniform.time n)
      exact front_value a sz (Counter.reg (d:=5+2) ⟨1,by omega⟩) n x r
        (Rank.enum J i) (hi.trans (Rank.position_enum (A:=J) i).symm))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
