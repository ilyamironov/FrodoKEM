import ReaderStoreBits
import ReaderExpr
import ReaderGuardOrder
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
variable {u c : ℕ} [NeZero u]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical QuantumSparseStorage.SlotGates
open Streaming.Formula (Item)
variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
  {W Q : ℕ → ℕ} (work : Counter input d (fun n _ _ => W n))
  (clock : Counter input d (fun n _ _ => Q n))

namespace Saved

def wireNumber (p : Profile) (w z : ℕ) :=
  if z < MatrixOracle.slots p then z else
    MatrixOracle.slots p + (Source.Translate.width p w + (1+(z-MatrixOracle.slots p)))

theorem pick_eq (j : Store.Point p q) :
    (Store.pick p w q k j).val = wireNumber p w (Rank.position j) := by
  rcases j with i|i|i <;>
    simp only [Rank.position_inl,Rank.position_inr,Rank.position_fin,Fintype.card_fin,
      Store.pick,Stage.down_eq,Stage.up_eq,Stage.two_left,Stage.two_right,Fin.val_castAdd,
      Fin.val_natAdd,Function.Embedding.refl_apply]
  · rw [wireNumber,ite_eq_left i.isLt]
  · rw [wireNumber,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  · rw [wireNumber,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def address (p : Profile) {k : ∀ n, X n → List ℕ → ℕ} (i : Counter input d k) :
    Counter input d (fun n x r => wireNumber p (W n) (k n x r)) :=
  let m := Counter.const (input:=input) (d:=d) (MatrixOracle.slots p)
  let width := (Counter.const (Source.Translate.spill p)).add (work.add (Counter.const 1))
  ((Read.lt i m).chooseCounter i
    (m.add (width.add ((Counter.const 1).add (i.sub m))))).congr (by
      intros; simp only [decide_eq_true_eq,wireNumber])

def mismatch (v : Store.Payload p) : Item input (d+2) (missing p) :=
  let g := formulaGates p
  let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let b := (readDatum v j).map (fun target b (_ _ : Bool) => decide (b = !target))
  let z : Item input (d+2) (missing p) := .bit g (Read.const false)
  .lut g b (.leaf g (address work.weaken.weaken p j)) z z

def scan (v : Store.Payload p) : Item input d (missing p) :=
  let g := formulaGates p
  let z : Item input d (missing p) := .bit g (Read.const false)
  .lut g (Read.const (fun b _ _ => decide (b = false)))
    (.vector g (pointCount clock p) (mismatch work v)) z z

def wires (p : Profile) (w q : ℕ) (_ : ℕ) (i : Store.Point p q) :=
  wireNumber p w (Rank.position i)

theorem scan_eq (v : Store.Payload p) (n : ℕ) (x : X n) (r : List ℕ) :
    (scan work clock v).val n x r =
      plan p (wires p (W n) (Q n) 0) (Store.check (Q n) v ()) := by
  let src := wires p (W n) (Q n) 0
  let F := fun j : Store.Point p (Q n) =>
    plan p src (eqBit (.var j) (!(Store.packed (Q n) v j)))
  have eq := Item.vector_rank (formulaGates p) (pointCount clock p) (mismatch work v)
    n x r F rfl (by
      intro j
      simp only [mismatch,Item.lut,Item.leaf,Item.bit,Item.ofScan,
        atReg,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      exact congrArg (fun y => plan p src (eqBit (.var j) (!y))) (datum_eq v (Q n) j))
  rw [Store.check,eqBit,plan,plan_anyOf]
  exact congrArg (fun e => Streaming.Formula.lut (formulaGates p)
    (fun b _ _ => decide (b = false)) e (Streaming.Formula.bit (formulaGates p) false)
      (Streaming.Formula.bit (formulaGates p) false)) eq

def batch (v : Store.Payload p) :
    Streaming.Formula.Batch.Reader (formulaGates p) input d (missing p)
      (fun n _ _ => singleBatch p (Store.check (Q n) v) (wires p (W n) (Q n)) (fun t _ => t)) :=
  Streaming.Formula.Batch.unitReader (fun _ _ _ => Fintype.card_unit) (by intros;rfl)
    (fun _ => (scan work.weaken.weaken clock.weaken.weaken v).scan.congr (by
      intro n x r _
      rw [scan_eq,Streaming.Formula.Batch.operand,dite_eq_left (by
        change 0 < Fintype.card Unit
        rw [Fintype.card_unit];exact Nat.zero_lt_one)]
      rfl))

def gateWidth (p : Profile) (w q k : ℕ) :=
  rawWidth p w q k + 1 + (rawWidth p w q k + 2)

def wireAt (v : Store.Payload p) (w q k : ℕ) (h : Store.extraBits p q ≤ k) :
    Wiring (Store.Point p q) Unit (single (Store.check q v)).Room (gateWidth p w q k + 1) :=
  Store.wire v w q k h

theorem placed (v : Store.Payload p) (w q k : ℕ) (h : Store.extraBits p q ≤ k) :
    Device.Placed (single (Store.check q v)) (wireAt v w q k h)
      (wires p w q 0) (fun _ => rawWidth p w q k) (rawWidth p w q k + 1) where
  input j := pick_eq j
  output _ := rfl
  temp _ := rfl

theorem room_min (p : Profile) (w q : ℕ) : Store.extraBits p q ≤ Store.minimum p w q :=
  Nat.le_add_left (Store.extraBits p q) (entryWidth p w + 3)

def compareFields (v : Store.Payload p) (w q k : ℕ) (h : Store.extraBits p q ≤ k) :=
  List.map (fields (p:=p) (w:=gateWidth p w q k)) (Store.compare v w q k h)

theorem program (v : Store.Payload p) (w q k : ℕ) (h : Store.extraBits p q ≤ k) :
    List.map (fields (p:=p) (w:=gateWidth p w q k))
      ((single (Store.check q v)).emit (wireAt v w q k h) (Header p)) =
        compareFields v w q k h := rfl

end Saved

def storeCompare (v : Store.Payload p) : Indexed input d (missing p) (fun n _ _ =>
    Saved.compareFields v (W n) (Q n) (Store.minimum p (W n) (Q n))
      (Saved.room_min p (W n) (Q n))) :=
  let width := storeWidth work clock p
  (indexedSingle
    (I:=fun n _ _ => Store.Point p (Q n)) (O:=fun _ _ _ => Unit)
    (w:=fun n => Saved.gateWidth p (W n) (Q n) (Store.minimum p (W n) (Q n)))
    (F:=fun n _ _ => Store.check (Q n) v)
    (src:=fun n _ _ => Saved.wires p (W n) (Q n))
    (dst:=fun _ _ _ t _ => t)
    (Saved.batch work clock v) (Counter.const 0) width (width.add (Counter.const 1))
    (fun n _ _ => Saved.wireAt v (W n) (Q n) (Store.minimum p (W n) (Q n)) (Saved.room_min p (W n) (Q n)))
    (fun n _ _ _ => Saved.placed v (W n) (Q n) _ (Saved.room_min p (W n) (Q n)))).congr
    (fun n _ _ _ => Saved.program v (W n) (Q n) (Store.minimum p (W n) (Q n))
      (Saved.room_min p (W n) (Q n)))

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
