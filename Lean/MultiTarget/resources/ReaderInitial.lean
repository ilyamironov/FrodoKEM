import ReaderRecord

/-! Initial one-hot state of a guard and a detector. There is no size
assumption on the bank. The unary threshold and the optional clock are
treated separately so the same state reader serves all tasks. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10500
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w q d : ℕ} [NeZero u] [NeZero c]
  {U W C : ℕ → ℕ} [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]
  {k t l b : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

namespace Init
theorem same_position {A : Type} [Fintype A] [Rank A] (x y : A) :
    Rank.position x = Rank.position y ↔ x = y :=
  ⟨fun h => (Rank.enum A).symm.injective (Fin.ext h),fun h => by rw [h]⟩

theorem origin (p : Profile) (w u : ℕ) [NeZero u] :
    Rank.position (Source.start p w u) = Rank.position (Source.start p 0 1) := by
  rfl

theorem zeroCount {j : Option (Fin c)} (i : Fin u) :
    decide ((Rank.position j+(c+1)*i.val) % (c+1) = 1) =
      decide (j = some 0) := by
  have h : Rank.position j < c+1 := by
    simpa only [Fintype.card_option,Fintype.card_fin] using Rank.position_lt j
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have e : 1 = Rank.position (some (0 : Fin c)) := rfl
  rw [e]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,same_position])

def query (probe : Bool) (i : ℕ) := if probe then some i else none

variable (a : Source.Family p U W) (sz : Sizes U C)
    (size : Counter (packetInput p U C true) d k)
    (base : Counter (packetInput p U C true) d t)
    (z : Counter (packetInput p U C true) d l)
    (probe : Bool) (idx : Counter (packetInput p U C true) d b)

def cell : Located p U C d :=
  let g := formulaGates p
  let off : Located p U C d := .bit g (Read.const false)
  let P := portCount a sz d
  let H := cutCount (C:=C) a d
  let S := cursorCount a sz d
  let T := (((Counter.const 2).mul size).add (Counter.const 2)).mul
    (Counter.const (Fintype.card (Option (Source.Adaptive.Readout.Tag p))))
  let K := size.add (Counter.const 1)
  let D := (caps sz d p).add (Counter.const 1)
  let N := (users sz d p).mul D
  let cut := z.sub P
  let cursor := cut.sub H
  let tag := cursor.sub S
  let before := tag.sub T
  let last := before.sub K
  let number := last.sub (Counter.const 1)
  let earlier := (Read.lt before idx).map (fun u => probe && !u)
  .choose (Read.lt z P) (.leaf g (base.add z))
    (.choose (Read.lt cut H) off
      (.choose (Read.lt cursor S)
        (.bit g (Read.same (Counter.const (Rank.position (Source.start p 0 1))) cursor))
        (.choose (Read.lt tag T) (History.bank a sz base tag)
          (.choose (Read.lt before K) (.bit g earlier)
            (.choose (Read.lt last (Counter.const 1)) (.bit g (Read.const (!probe)))
              (.choose (Read.lt number N)
                (.bit g (Read.same (number.mod D) (Counter.const 1))) off))))))

private theorem notLeft (m i : ℕ) : ¬m+i < m := Nat.not_lt.mpr (Nat.le_add_right _ _)

theorem cell_eq (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (i : Cell p (W n) (U n) (C n) (k n x r))
    (h : l n x r = Rank.position i) :
    (cell a sz size base z probe idx).val n x r =
      plan p (Device.consecutive (t n x r))
        (prepare (n:=2*a.uniform.time n) (Stage.empty p (W n)) (query probe (b n x r)) i) := by
  simp only [cell,Streaming.Formula.Item.choose,Streaming.Formula.Item.ofScan,
    Streaming.Formula.Item.bit,Streaming.Formula.Item.leaf,decide_eq_true_eq,h]
  cases i with
  | port j =>
    rw [rank_port,ite_eq_left (Rank.position_lt _)]
    rfl
  | halted y =>
    rw [rank_halted,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,
      ite_eq_left (Rank.position_lt _)]
    rfl
  | cursor j =>
    rw [rank_cursor,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,
      ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,ite_eq_left (Rank.position_lt _),
      ← origin p (W n) (U n)]
    simp only [prepare,value,Source.Adaptive.Readout.initial,liveBit,plan]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,same_position])
  | tag j v =>
    have bound : Rank.position v + Fintype.card (Option (Source.Adaptive.Readout.Tag p))*j.val <
        (2*k n x r+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p)) := by
      have hv := Rank.position_lt v
      have hj := Nat.mul_le_mul_left (Fintype.card (Option (Source.Adaptive.Readout.Tag p))) j.isLt
      rw [Nat.mul_succ] at hj
      rw [Nat.mul_comm (2*k n x r+2)]
      omega
    rw [rank_tag,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,
      ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,
      ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,ite_eq_left bound,prepare]
    apply History.bank_eq
    rw [h,rank_tag,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  | before j =>
    simp only [rank_before,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,ite_eq_left j.isLt]
    cases probe <;> simp [prepare,value,Source.Adaptive.Readout.initial,liveBit,threshold,query,plan]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp)
  | last =>
    simp only [rank_last,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,
      ite_eq_left (show 0 < 1 by decide)]
    cases probe <;> rfl
  | number j v =>
    have hv : Rank.position v < C n+1 := by
      simpa only [Fintype.card_option,Fintype.card_fin] using Rank.position_lt v
    have bound : Rank.position v+(C n+1)*j.val < U n*(C n+1) := by
      have hj := Nat.mul_le_mul_left (C n+1) j.isLt
      rw [Nat.mul_succ] at hj
      rw [Nat.mul_comm (U n)]
      omega
    simp only [rank_number,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left,ite_eq_left bound]
    rw [zeroCount]
    have hc : 0 < C n := NeZero.pos _
    simp only [prepare,value,Source.Adaptive.Readout.initial,liveBit,Source.Adaptive.Readout.counter,dite_eq_left hc,plan]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact eq_comm)
  | refusal j ct =>
    simp only [rank_refusal,ite_eq_right (notLeft _ _),Nat.add_sub_cancel_left]
    rfl

end Init
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
