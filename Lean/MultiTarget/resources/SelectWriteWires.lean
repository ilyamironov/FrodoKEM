import SelectWriteGates

/-! Mount the two guards and record bank on a larger register, with all
non-participating wires and both address buses left arbitrary. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control AddressWire.Install
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

def extra {s : ℕ} (wire : Fin s → Fin n) (a b : Fin n) : Fin (s+2) → Fin n :=
  Fin.addCases wire (fun i => if i = 0 then a else b)

@[simp] theorem first {s : ℕ} (wire : Fin s → Fin n) (a b : Fin n) (k : Fin s) :
    extra wire a b (atBit k) = wire k := by simp [extra,atBit]

@[simp] theorem guardPin {s : ℕ} (wire : Fin s → Fin n) (a b : Fin n) :
    extra wire a b (en s) = a := by simp [extra,en]

@[simp] theorem tempPin {s : ℕ} (wire : Fin s → Fin n) (a b : Fin n) :
    extra wire a b (tmp s) = b := by simp [extra,tmp]

theorem extra_inj {s : ℕ} (wire : Fin s → Fin n) (a b : Fin n)
    (inj : Function.Injective wire) (ab : a ≠ b)
    (left : ∀ k, wire k ≠ a) (right : ∀ k, wire k ≠ b) :
    Function.Injective (extra wire a b) := by
  intro i j
  revert j
  refine Fin.addCases ?_ ?_ i
  · intro k j
    refine Fin.addCases ?_ ?_ j
    · intro l e
      simp only [extra,Fin.addCases_left] at e
      rw [inj e]
    intro l e
    simp only [extra,Fin.addCases_left,Fin.addCases_right] at e
    split at e
    · exact (left k e).elim
    · exact (right k e).elim
  · intro k j
    refine Fin.addCases ?_ ?_ j
    · intro l e
      simp only [extra,Fin.addCases_left,Fin.addCases_right] at e
      split at e
      · exact (left l e.symm).elim
      · exact (right l e.symm).elim
    intro l e
    have hk : k = 0 ∨ k = 1 := by omega
    have hl : l = 0 ∨ l = 1 := by omega
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> simp_all [extra,Ne.symm ab]

structure Board (n m b d : ℕ) where
  pins : Fin (span m b d) ↪ Fin n
  time : Fin d → Fin n
  op : Fin n
  tmp₀ : Fin n
  tmp₁ : Fin n
  distinct : ∀ i, Function.Injective (extra (extra pins (time i) tmp₀) op tmp₁)

namespace Board
variable (B : Board n m b d)
def wires (i : Fin d) : Fin (span m b d+2+2) ↪ Fin n :=
  ⟨_,B.distinct i⟩

def data (r : Header p) (v : Bits n) (x : Bits m) (rows : Fin d → Bits b) :=
  UniformGate.Placement.put B.pins v (BitRecord.frame r x rows (fun _ => false))

private theorem basic {s : ℕ} (g : Fin s → Fin n) (a b : Fin n)
    (inj : Function.Injective (extra g a b)) (i : Fin s) :
    g i ≠ a ∧ g i ≠ b := by
  constructor
  · intro e
    exact nend i (inj (by rw [first,e,guardPin]))
  · intro e
    exact ntmp i (inj (by rw [first,e,tempPin]))

private theorem outside (i : Fin d) (k : Fin (span m b d)) :
    B.pins k ≠ B.time i ∧ B.pins k ≠ B.tmp₀ ∧ B.pins k ≠ B.op ∧ B.pins k ≠ B.tmp₁ := by
  have inner : Function.Injective (extra B.pins (B.time i) B.tmp₀) := by
    intro a c eq
    exact (atBit_eq a c).mp (B.distinct i (by rw [first,first,eq]))
  have x := basic _ _ _ inner k
  have y := basic _ _ _ (B.distinct i) (atBit k)
  rw [first] at y
  exact ⟨x.1,x.2,y⟩

theorem placed (i : Fin d) (r : Header p) (v : Bits n)
    (h₀ : v B.tmp₀ = false) (h₁ : v B.tmp₁ = false)
    (x : Bits m) (rows : Fin d → Bits b) :
    UniformGate.Placement.put (B.wires i) v (marked r x rows (v B.op) (v (B.time i))) =
      B.data r v x rows := by
  refine UniformGate.Placement.put_eq _ _ _ _ rfl ?_ ?_
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro l
        change (marked r x rows _ _).2 (atBit (atBit l)) =
          (B.data r v x rows).2 (B.wires i (atBit (atBit l)))
        simp only [marked,wires,Function.Embedding.coeFn_mk,first,source,data,UniformGate.Placement.read]
      intro l
      have hl : l = 0 ∨ l = 1 := by omega
      rcases hl with rfl|rfl
      · change (marked r x rows _ _).2 (atBit (en _)) = (B.data r v x rows).2 (B.wires i (atBit (en _)))
        simp only [marked,wires,Function.Embedding.coeFn_mk,first,guardPin,source,enable,data]
        exact (UniformGate.Placement.outside _ _ _ _ (fun l => (B.outside i l).1)).symm
      · change (marked r x rows _ _).2 (atBit (tmp _)) = (B.data r v x rows).2 (B.wires i (atBit (tmp _)))
        simp only [marked,wires,Function.Embedding.coeFn_mk,first,tempPin,source,scratch,data]
        exact ((UniformGate.Placement.outside _ _ _ _ (fun l => (B.outside i l).2.1)).trans h₀).symm
    intro k
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl|rfl
    · change (marked r x rows _ _).2 (en _) = (B.data r v x rows).2 (B.wires i (en _))
      simp only [marked,wires,Function.Embedding.coeFn_mk,guardPin,enable,data]
      exact (UniformGate.Placement.outside _ _ _ _ (fun l => (B.outside i l).2.2.1)).symm
    · change (marked r x rows _ _).2 (tmp _) = (B.data r v x rows).2 (B.wires i (tmp _))
      simp only [marked,wires,Function.Embedding.coeFn_mk,tempPin,scratch,data]
      exact ((UniformGate.Placement.outside _ _ _ _ (fun l => (B.outside i l).2.2.2)).trans h₁).symm
  · intro j hj
    refine (UniformGate.Placement.outside _ _ _ _ ?_).symm
    intro k
    simpa only [wires,Function.Embedding.coeFn_mk,first] using hj (atBit (atBit k))

end Board

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
