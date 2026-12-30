import SecurityProofs.Quantum.SparseSlotCost
import SecurityProofs.Quantum.SparsePort

/-!
# A fixed number of sparse seed slots

The address and the permutation on the answer wires are caller circuits.
A query routes the addressed cell once, decompresses, performs the answer
permutation, recompresses and reverses the routing. The answer can include
a prekey obtained from a separate shared oracle.
-/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open QuantumSparseHadamard QuantumPuncture QuantumExtract
open QuantumDecapInstrument.Sequence NormalForm.BitCircuit
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open private QuantumSparseHadamard.axisInner from SecurityProofs.Quantum.SparseHadamardIndex
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false

/-- q bounds the query count on the whole path, including adjoints.
The address price includes copying the selected address to a clean bank. -/
def readWork (q a b address write : ℕ) :=
  2 * address + 2 * routeBudget (q+2) a b + 2 * (8*b+1) + write

/-- A row test includes checking both tags and the public target and
performing one re-encryption. Padded, inactive slots receive the same charge. -/
def extractWork (q a test : ℕ) := (q+2) * (2*test + a + 3)

/-- Two routing banks, payload ladder, address, Boolean scratch, match
and prefix flags, extraction result, and caller scratch. -/
def space (q a b scratch : ℕ) :=
  2*((q+2)*(a+b+2)) + (b+1) + b + a + routeBudget (q+2) a b +
  2*(q+2) + (a+1) + scratch

variable {X R Z : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]
  {a b : ℕ}

def seedBits (p : Frodo.KEM.Profile) :
    Figure5Profile.Seed p ≃ Word (8 * p.seedSEBytes) :=
  (SeededEncryption.bytesEquiv p.seedSEBytes).symm.trans (bytesBits p.seedSEBytes)

def code (e : R ≃ Word b) (y : R) : BitVec b := BitVec.ofFin ((finWord b).symm (e y))

theorem code_injective (e : R ≃ Word b) : Function.Injective (code e) :=
  fun _ _ h => e.injective ((finWord _).symm.injective (congrArg BitVec.toFin h))

theorem layout (cx : Address X a) (e : R ≃ Word b) (q : ℕ) :
    Function.Injective (fun r : {s : Register X R // s.val.length ≤ q+2} =>
      packed (q+2) cx (code e) r.val) ∧
    Fintype.card (TableBits (q+2) a b) = (q+2)*(a+b+2) :=
  ⟨packed_injective cx (code_injective e), by
    simp only [TableBits,Slot,Val,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
      Fintype.card_fin]; ring⟩

/-- The fixed-width "none" cell and payload use a presence flag and b wires. -/
def decompressBits (b : ℕ) (x : Option (Word b) → ℂ) : Option (Word b) → ℂ :=
  enabledLayer (tensor b) (enabledLayer (tensor b) x ∘ Equiv.swap none (some (zero b)))

theorem decompressBits_eq (e : R ≃ Word b) (x : Cell R) (i : Option R) :
    decompressBits b (fun t => x (t.map e.symm)) (i.map e) = decompress R x i := by
  have sum : (∑ j : Word b, x (some (e.symm j))) = ∑ j : R, x (some j) :=
    e.symm.sum_comp (fun y => x (some y))
  have factor : w b = (((Real.sqrt (Fintype.card R : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [coeff, Fintype.card_congr e.symm]
  have layerEq (v : Option (Word b) → ℂ) : enabledLayer (tensor b) v = layer b v := by
    funext t
    cases t with
    | none => rfl
    | some j => exact tensor_eval _ _ j
  unfold decompressBits
  rw [layerEq, layerEq]
  change cellCircuit b _ (i.map e) = _
  rw [decompress_apply, QuantumSparseHadamard.axisInner]
  cases i with
  | none =>
    change cellCircuit b _ none = _
    rw [circuit_blank]
    change w _ * (∑ j, x (some (e.symm j))) = _
    rw [sum, factor]
    change _ = x none - _ * (axis _ none)
    simp [axis, QuantumExtract.empty, flat]
  | some j =>
    change cellCircuit b _ (some (e j)) = _
    rw [circuit_present]
    change x (some (e.symm (e j))) + w _ * (x none - w _ * (∑ j, x (some (e.symm j)))) = _
    rw [sum, factor, Equiv.symm_apply_apply]
    change _ = x (some j) - _ * (axis _ (some j))
    simp [axis, QuantumExtract.empty, flat]
    ring

abbrev Banks (m a b : ℕ) := (TableBits m a b → Bool) × (PartBits m a b → Bool)

def readCharge (q a b address write : ℕ) (i j : Option (Word b)) :=
  let cost (o : Option (Word b)) :=
    let raw := QuantumSparseHadamard.encode b o
    (tensor b).size + (ladder b raw.2 true raw.1 (zero b)).2 + (tensor b).size
  2 * address + 2 * routingCost (q+2) a b + (cost i + cost j) + write

theorem readCharge_le (q a b address write : ℕ) (i j : Option (Word b)) :
    readCharge q a b address write i j ≤ readWork q a b address write := by
  have hr := routing_bound (q+2) a b
  simp only [readCharge, tensor_size, ladder_clean, readWork]
  omega

theorem routingScratch {I O : Type} [Fintype O] (f : O → Expr I) :
    (∑ o, (Reversible.layout (f o)).width) ≤ Reversible.layerCost f := by
  unfold Reversible.layerCost
  apply Finset.sum_le_sum
  intro o _
  rw [(Reversible.compute_cost _).2, Reversible.clean_cost]
  omega

theorem space_le (q a b scratch : ℕ) :
    let m := q + 2
    Fintype.card (TableBits m a b) + Fintype.card (PartBits m a b) + b + a +
    ((∑ o, (Reversible.layout (splitFormula m a b o)).width) +
      (∑ o, (Reversible.layout (mergeFormula m a b o)).width)) +
      2*m + (a+1) + scratch ≤ space q a b scratch := by
  intro m
  have hr := (Nat.add_le_add (routingScratch (splitFormula m a b))
    (routingScratch (mergeFormula m a b))).trans (routing_bound m a b)
  have card : Fintype.card (TableBits m a b) = m*(a+b+2) := by
    simp only [TableBits,Slot,Val,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,
      Fintype.card_fin]; ring
  rw [card, show Fintype.card (PartBits m a b) = 1+b+m*(a+b+2) by
    change Fintype.card (Val b ⊕ TableBits m a b) = _; rw [Fintype.card_sum, card]; simp [Val]]
  unfold space
  change _ ≤ 2 * (m * (a + b + 2)) + (b + 1) + b + a + routeBudget m a b +
    2*m + (a+1) + scratch
  omega
