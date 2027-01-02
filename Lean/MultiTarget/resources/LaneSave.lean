import LaneVerify
import LowSaveInvoice

/-! Insert the guarded lane operation in the schedule which already has
    the reply sweep. The remaining pieces use their original enable pins. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev Remaining := {r : Kind // r ≠ .saveReply ∧ r ≠ .lanePost}

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (piece : Remaining → Engine a sz)
    (j : ℕ)
local notation "lane₀" => engineFrom a sz (layout a sz) (layout_val a sz)

def fill (r : Save.Remaining) : Engine a sz :=
  if h : r.val = .lanePost then lane₀ else piece ⟨r.val,r.property,h⟩

def body := Save.body a sz (fill a sz piece)

theorem filled
    (rest : ∀ r, ImplementsEnabled a sz r.val (piece r)) (r : Save.Remaining) :
    ImplementsEnabled a sz r.val (fill a sz piece r) := by
  unfold fill
  split
  · rename_i h
    rw [h]
    exact enabled a sz
  · rename_i h
    exact rest ⟨r.val,r.property,h⟩

theorem executes
    (rest : ∀ r, ImplementsEnabled a sz r.val (piece r)) :
    Machine.ExecutesBody a sz (body a sz piece) :=
  Save.executes a sz _ (filled a sz piece rest)

theorem corresponds
    (rest : ∀ r, ImplementsEnabled a sz r.val (piece r)) (base : Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a (fun _ : Unit => base) j (build a sz (body a sz piece) j) :=
  Save.corresponds a sz _ j (filled a sz piece rest) base

theorem costs (ell : ℕ → ℕ) (h : Poly fun n => 2^(ell n)) :
    (Poly fun n => 6516*(majorant a sz (body a sz piece) ell n)^7) ∧
    (Poly fun n => 1004*(majorant a sz (body a sz piece) ell n)^5) ∧
    ∀ n, fullTime a sz (body a sz piece) ell n ≤ 6516*(majorant a sz (body a sz piece) ell n)^7 ∧
      fullSpace a sz (body a sz piece) ell n ≤ 1004*(majorant a sz (body a sz piece) ell n)^5 :=
  Save.costs a sz (fill a sz piece) ell h

/-- The six uninstantiated engines in their original execution order. -/
def remainingOrder : List Remaining :=
  [⟨.gate,by decide⟩, ⟨.expand,by decide⟩, ⟨.digest,by decide⟩,
    ⟨.observe,by decide⟩, ⟨.response,by decide⟩, ⟨.restore,by decide⟩]

variable (z : Packet p (U j) (C j))
local notation "xs" => Engine.code (body a sz piece) j z
local notation "Q" => a.uniform.time j

private theorem separate (fee : List (AddressWire.Instr p (placeWidth a sz j+1)) → ℕ)
    (empty : fee [] = 0) :
    (schedule.map (fun r => fee (Save.raw a sz (fill a sz piece) j z r))).sum =
      (remainingOrder.map (fun r => fee ((piece r).code j z))).sum + fee (layout a sz j).code := by
  let f := fun r => fee ((piece r).code j z)
  let g := f ⟨.gate,by decide⟩
  let e := f ⟨.expand,by decide⟩
  let d := f ⟨.digest,by decide⟩
  let o := f ⟨.observe,by decide⟩
  let b := f ⟨.response,by decide⟩
  let r := f ⟨.restore,by decide⟩
  let c := fee (layout a sz j).code
  change g+(e+(d+(c+(o+(b+(fee []+(r+0))))))) = g+(e+(d+(o+(b+(r+0))))) + c
  rw [empty]
  omega

/-- The charge of the lane's two enable gates is part of the 28 control
    gates already counted for the seven guarded operations. -/
theorem charge (fee : ℕ) :
    AddressWire.charge fee xs =
      AddressWire.charge fee (selection a sz j z) +
        ((remainingOrder.map (fun r => AddressWire.charge fee ((piece r).code j z))).sum +
          AddressWire.charge fee (layout a sz j).code) +
        (Save.code a sz j).length + 28 := by
  rw [body,Save.charge,separate a sz piece j z (AddressWire.charge fee) rfl]

theorem counts {t : ℕ} (coin : Coins p t) :
    (AddressWire.run xs).calls =
      4*U j + (remainingOrder.map (fun r => (AddressWire.run ((piece r).code j z)).calls)).sum + 4 ∧
    (AddressWire.compile coin xs).queries =
      4*(2*(Q+Q)+2) +
        (remainingOrder.map (fun r => (AddressWire.compile coin ((piece r).code j z)).queries)).sum := by
  have one := (layout a sz j).queries coin
  rw [body,(Save.counts a sz (fill a sz piece) j z coin).1,
    (Save.counts a sz (fill a sz piece) j z coin).2,
    separate a sz piece j z (fun ops => (AddressWire.run ops).calls) rfl,
    separate a sz piece j z (fun ops => (AddressWire.compile coin ops).queries) rfl,
    one.1,one.2,Nat.add_zero,Nat.add_assoc]
  exact ⟨rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
