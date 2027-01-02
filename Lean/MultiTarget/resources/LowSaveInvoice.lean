import LowSaveBody

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (piece : Remaining → Engine a sz)
    (j : ℕ)
variable (z : Packet p (U j) (C j))
local notation "xs" => Engine.code (body a sz piece) j z
local notation "Q" => a.uniform.time j

/-- Every other opcode appears in the static schedule, including those
    inactive on all branches of a particular execution. -/
def raw (r : Kind) : List (AddressWire.Instr p (placeWidth a sz j+1)) :=
  if h : r = .saveReply then [] else (piece ⟨r,h⟩).code j z

private def overhead (fee : ℕ) (r : Kind) : ℕ :=
  if r = .saveReply then AddressWire.charge fee (Save.code a sz j) else 2*(tags r).length

theorem charge (fee : ℕ) :
    AddressWire.charge fee xs =
      AddressWire.charge fee (selection a sz j z) +
        (schedule.map (fun r => AddressWire.charge fee (raw a sz piece j z r))).sum +
        (Save.code a sz j).length + 28 := by
  let block := fun r => AddressWire.charge fee ((parts a sz piece r).code j z)
  let rest := fun r => AddressWire.charge fee (raw a sz piece j z r)
  have one (r : Kind) : block r = rest r + overhead a sz j fee r := by
    dsimp only [block,rest,parts,raw,overhead]
    by_cases h : r = .saveReply
    · subst r
      simp only [dite_true,ite_true,AddressWire.charge, List.map_nil,List.sum_nil,zero_add,engine]
    · rw [dite_eq_right h,dite_eq_right h,ite_eq_right h,wrap_charge]
  have many (rs : List Kind) :
      (rs.map block).sum = (rs.map rest).sum + (rs.map (overhead a sz j fee)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,one,ih]
      omega
  have fees : (schedule.map (overhead a sz j fee)).sum =
      AddressWire.charge fee (Save.code a sz j) + 28 := by
    let v := AddressWire.charge fee (Save.code a sz j)
    change 16+(2+(2+(2+(2+(2+(v+(2+0))))))) = v + 28
    omega
  rw [body,exact_charge,many,fees,(price a sz j fee).2.1,← Nat.add_assoc,← Nat.add_assoc]

theorem counts {t : ℕ} (coin : Coins p t) :
    (AddressWire.run xs).calls =
      4*U j + (schedule.map (fun r => (AddressWire.run (raw a sz piece j z r)).calls)).sum ∧
    (AddressWire.compile coin xs).queries =
      4*(2*(Q+Q)+2) +
        (schedule.map (fun r => (AddressWire.compile coin (raw a sz piece j z r)).queries)).sum := by
  have e (r : Kind) (x y : ℕ) :
      (AddressWire.run ((parts a sz piece r).code j z)).weighted x y 0 =
      (AddressWire.run (raw a sz piece j z r)).weighted x y 0 := by
    unfold parts raw
    by_cases h : r = .saveReply
    · rw [dite_eq_left h,dite_eq_left h]
      exact (price a sz j 0).2.2 x y
    · rw [dite_eq_right h,dite_eq_right h,wrap_code,AddressWire.weighted_append,AddressWire.weighted_append,
        Route.elementary_weighted _ (guard_elementary a sz j r),zero_add,add_zero]
  have result := body_queries a sz (parts a sz piece) j z coin
  have sub (r : Kind) : (AddressWire.compile coin ((parts a sz piece r).code j z)).queries =
      (AddressWire.compile coin (raw a sz piece j z r)).queries := by
    rw [AddressWire.queries,AddressWire.queries,e]
  simp only [body,Program.weighted_calls,sub,e] at result ⊢
  exact result

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
