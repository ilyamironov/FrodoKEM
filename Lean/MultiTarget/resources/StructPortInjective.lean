import StructPortRouteLive

/-! Physical layout of the exposed cell, including the scratch
for decoding and the separate XOR destination. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture QuantumSparseHadamard
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private QuantumSparseStorage.SlotGates.encode_injective from SecurityProofs.Quantum.SparseSlotCost
variable {X R : Type} {a b : ℕ} {p : Profile}
local notation "DB" => QuantumSparseStorage.Register X R

theorem live_inj [LinearOrder X] [Fintype X] (q : ℕ) (tag : X → Figure5QuantumCPA.Addr p)
    (cx : Address X a) (e : R ≃ Word b) {z y : Visible X p b} {r s : DB}
    (hr : r.val.length ≤ q+2) (hs : s.val.length ≤ q+2)
    (eq : live q tag cx e z r = live q tag cx e y s) : z = y ∧ r = s := by
  have atPin (j : Pin (q+2) a b (extra b)) :=
    congrFun (congrArg Prod.snd eq) (ix (q+2) a b (extra b) j)
  simp only [live,before,at_ix] at atPin
  have tables : packed (q+2) cx (code e) r = packed (q+2) cx (code e) s :=
    funext fun i => atPin (tab i)
  have db : r = s := congrArg Subtype.val
    (packed_injective (q:=q+2) cx (code_inj e) (a₁:=⟨r,hr⟩) (a₂:=⟨s,hs⟩) tables)
  refine ⟨?_,db⟩
  have x : z.1 = y.1 := by
    apply QuantumSparseStorage.SlotGates.encode_injective cx
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact atPin (key ⟨i,hi⟩)
  have hv : head tag z = head tag y := congrArg Prod.fst eq
  have aux (j : extraSlot b) :
      pad z.2.2.2.1 z.2.2.2.2 (addr b j) = pad y.2.2.2.1 y.2.2.2.2 (addr b j) :=
    atPin (rest (addr b j))
  refine Prod.ext x (Prod.ext (congrArg (fun f : Header p => f.1) hv) (Prod.ext
    (congrArg (fun f : Header p => f.2.2) hv) (Prod.ext ?_ ?_)))
  · simpa [pad] using aux (.inr (.inr 1))
  · funext i
    simpa [pad] using aux (.inr (.inl i))

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
