import SparseController
import SparseCost
import Storage


/-! A bounded monitor state fits a fixed bank of seed slots.
All other coordinates of its basis label are retained verbatim. -/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open QuantumSparseStorage QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Control Fintype
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false

variable {I O Y : Type}

def mapSpace (Y : Type) (f : I → O) : (h : ℕ) → Space I Y h → Space O Y h :=
  Nat.rec (motive := fun h => Space I Y h → Space O Y h) f
    (fun _ g x => (x.1,g x.2))

theorem mapSpace_inj (Y : Type) {f : I → O} {w : I → ℕ} {q : ℕ}
    (hf : ∀ i j, w i ≤ q → w j ≤ q → f i = f j → i = j)
    (h : ℕ) (i j : Space I Y h)
    (hi : recordWeight w Y h i ≤ q) (hj : recordWeight w Y h j ≤ q)
    (he : mapSpace Y f h i = mapSpace Y f h j) : i = j := by
  induction h with
  | zero => exact hf i j hi hj he
  | succ h ih =>
    change Y × Space I Y h at i j
    apply Prod.ext
    · have hh := congrArg Prod.fst he; exact hh
    exact ih i.2 j.2 hi hj (congrArg Prod.snd he)

variable {F M Z X R : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
  [Fintype F] [Fintype Y] [Fintype M] [Fintype Z] {a b : ℕ}
  (cx : Address X a) (e : R ≃ Word b)

abbrev Packed (F M Z Y : Type) (h q a b : ℕ) :=
  F × Space (M × Z × (TableBits (q+2) a b → Bool)) Y h

def packBase (q : ℕ) (i : M × Z × DB X R) :=
  (i.1,i.2.1,packed (q+2) cx (code e) (encode i.2.2))

theorem packBase_inj (q : ℕ) (i j : M × Z × DB X R)
    (hi : right weight i ≤ q) (hj : right weight j ≤ q)
    (he : packBase cx e q i = packBase cx e q j) : i = j := by
  simp only [packBase,Prod.mk.injEq] at he
  refine Prod.ext he.1 (Prod.ext he.2.1 ?_)
  have h := @(layout cx e q).1 ⟨encode i.2.2,le_trans hi (Nat.le_add_right q 2)⟩
    ⟨encode j.2.2,le_trans hj (Nat.le_add_right q 2)⟩ he.2.2
  exact Function.LeftInverse.injective (f:=QuantumSparseStorage.encode) (g:=decode) decode_encode
    (congrArg Subtype.val h)

/-- Apply this to controller_prefix with q = 2*(Q+d). The register F
is the flag, M the response, Z the workspace and Y a history label. -/
theorem support_embedding {q h : ℕ} {v : State (F × Space (M × Z × DB X R) Y h)}
    (hv : Within (right (recordWeight (right weight) Y h)) q v) :
    Function.Injective (fun i : {j // v j ≠ 0} =>
      ((i.val.1,mapSpace Y (packBase cx e q) h i.val.2) : Packed F M Z Y h q a b)) := by
  intro i j he
  apply Subtype.ext
  apply Prod.ext
  · have hh := congrArg Prod.fst he; exact hh
  exact mapSpace_inj Y (packBase_inj cx e q) h _ _
    (le_of_not_gt fun h => i.property (hv i.val h))
    (le_of_not_gt fun h => j.property (hv j.val h)) (congrArg Prod.snd he)

theorem packed_card (F M Z Y : Type) [Fintype F] [Fintype M] [Fintype Z] [Fintype Y]
    (h q a b : ℕ) :
    card (Packed F M Z Y h q a b) =
      card F * (card M * (card Z * 2^((q+2)*(a+b+2))) * card Y ^ h) := by
  unfold Packed
  rw [card_prod, Storage.space_card]
  have width : card (TableBits (q+2) a b) = (q+2)*(a+b+2) := by
    simp only [TableBits,Slot,Val,card_prod,card_sum,card_unit,card_fin]
    ring
  simp only [card_prod, card_fun, width, card_bool]

end
end Frodo.Security.SeedOnly.SparseDB
