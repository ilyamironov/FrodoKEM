import ReaderStoreBudget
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
namespace Saved

/-! The decoded database is a fixed-profile list. Table wires past
its occupancy carry the same empty row, at every public capacity. -/
variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
  {k : ∀ n, X n → List ℕ → ℕ} (v : Store.Payload p)

def savedBit (a : Store.Payload p) (i : ℕ) (j : Fin (columns p)) :=
  QuantumSparseStorage.SlotGates.row (canonical p) (SparseDB.code (SparseDB.seedBits p)) (QuantumSparseStorage.encode a.2.2).val[i]?
    ((rowIndex (addressWidth p) (8*p.seedSEBytes)).symm j)

def dbBit (i : ℕ) : Bool :=
  savedBit v (i / columns p) ⟨i % columns p,Nat.mod_lt _ (by unfold columns;omega)⟩

theorem dbBit_eq (q : ℕ) (i : Fin (Stage.db p q)) :
    dbBit v i.val = Store.packed q v (.inr (.inr i)) := by
  let r := 2*(q+q)+Fintype.card (Derive p)
  let e := tableIndex r (addressWidth p) (8*p.seedSEBytes)
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  let j := rowIndex (addressWidth p) (8*p.seedSEBytes) b
  have hv : (e (a,b)).val = j.val + columns p*a.val := rfl
  have h : j.val < columns p := j.isLt
  have hd : (e (a,b)).val / columns p = a.val := by
    rw [hv,Nat.add_mul_div_left _ _ (by omega : 0 < columns p),Nat.div_eq_of_lt h,zero_add]
  have hm : (⟨(e (a,b)).val % columns p,Nat.mod_lt _ (by unfold columns;omega)⟩ :
      Fin (columns p)) = j := by
    apply Fin.ext
    exact (congrArg (· % columns p) hv).trans
      ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt h))
  unfold dbBit
  rw [hd,hm]
  change savedBit v a.val j = rowBank (canonical p) r v.2.2 (e.symm (e (a,b)))
  rw [Equiv.symm_apply_apply]
  unfold savedBit j
  rw [Equiv.symm_apply_apply]
  rfl

def fixedPart (i : ℕ) : Bool :=
  if h : i < MatrixOracle.slots p then v.1 ⟨i,h⟩
  else if l : i-MatrixOracle.slots p < 8*p.secBytes then
    Store.packed 0 v (.inr (.inl ⟨_,l⟩))
  else false

def datum (i : ℕ) : Bool :=
  if i < MatrixOracle.slots p+8*p.secBytes then fixedPart v i
  else dbBit v (i-(MatrixOracle.slots p+8*p.secBytes))

theorem datum_eq (q : ℕ) (i : Store.Point p q) :
    datum v (Rank.position i) = Store.packed q v i := by
  rcases i with i|i|i
  · change datum v i.val = v.1 i
    rw [datum,ite_eq_left (by omega),fixedPart,dite_eq_left i.isLt]
  · rw [datum,Rank.position_inr,Rank.position_inl,Rank.position_fin,Fintype.card_fin,
      ite_eq_left (by omega),fixedPart,dite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel_left,dite_eq_left i.isLt]
    rfl
  · rw [datum,Rank.position_inr,Rank.position_inr,Rank.position_fin,Fintype.card_fin,
      Fintype.card_fin,ite_eq_right (by omega),← Nat.add_assoc,Nat.add_sub_cancel_left,dbBit_eq]

theorem take_row {T : Type} (xs : List T) (i : ℕ) :
    xs[min i xs.length]? = xs[i]? := by
  by_cases h : i < xs.length
  · rw [min_eq_left h.le]
  · rw [min_eq_right (by omega),List.getElem?_eq_none (Nat.le_refl _),
      List.getElem?_eq_none (by omega)]

def readDB (i : Counter input d k) : Read input d (fun n x r => dbBit v (k n x r)) :=
  let rows := (QuantumSparseStorage.encode v.2.2).val
  let len := Counter.const (input:=input) (d:=d) (columns p)
  let col := Read.truncate (columns p) (i.mod len)
  let num := Read.truncate rows.length (i.div len)
  ((num.pair col).map (fun b => savedBit v b.1.val
    ⟨b.2.val % columns p,Nat.mod_lt _ (by unfold columns;omega)⟩)).congr (by
      intro n x r _
      have h := Nat.mod_lt (k n x r) (show 0 < columns p by unfold columns;omega)
      simp only [dbBit,cap,min_eq_left h.le,Nat.mod_mod,savedBit,take_row,rows])

def readDatum (i : Counter input d k) : Read input d (fun n x r => datum v (k n x r)) :=
  let span := MatrixOracle.slots p+8*p.secBytes
  let count := Counter.const (input:=input) (d:=d) span
  ((Read.lt i count).chooseRead ((Read.truncate span i).map (fun j => fixedPart v j.val))
    (readDB v (i.sub count))).congr (by
      intro n x r _
      dsimp only [span]
      by_cases h : k n x r < MatrixOracle.slots p+8*p.secBytes
      · simp only [datum,decide_eq_true_eq,ite_eq_left h,cap,min_eq_left h.le]
      · simp only [datum,decide_eq_true_eq,ite_eq_right h])

end Saved

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
