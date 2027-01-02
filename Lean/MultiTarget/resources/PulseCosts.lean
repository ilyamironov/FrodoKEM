import PulseCheck
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open Control.Structural (Pass Inst tick)
open NormalForm.BitCircuit Hardware QuantumSparseStorage.Reversible
variable {b k d : ℕ}

def count (b : ℕ) := Fintype.card (Time b)
def width (p : Profile) (w u c b d : ℕ) := widthBound p w u c d + (count b + 1)
def perBit (p : Profile) (w u c b : ℕ) :=
  Record.checkCost p + rowBound p w u c + (Fintype.card (Key p w u c) * count b * 11 + 2)
def price (p : Profile) (w u c b d : ℕ) :=
  width p w u c b d * (2 * perBit p w u c b + 1)

theorem pins (p : Profile) (w u c b : ℕ) (le : k ≤ d) :
    Fintype.card (Pin p w u c b k) ≤ width p w u c b d := by
  unfold Pin
  rw [width,Fintype.card_sum,Fintype.card_option]
  exact Nat.add_le_add_right ((small ..).trans (width_mono _ _ _ _ le)) _

theorem price_le {I : Type} (F : Pin p w u c b k → Expr I)
    (h : ∀ i, (F i).size ≤ perBit p w u c b) (le : k ≤ d) :
    layerCost F ≤ price p w u c b d := by
  unfold layerCost
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    show (clean (F i)).gates ≤ 2 * perBit p w u c b + 1 from ?_)) ?_
  · rw [clean_cost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h i)) _
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (pins _ _ _ _ _ le)

variable (f : Output p w u → Bool) [NeZero u]
theorem layer_le (op : Opcode p) (le : k ≤ d) :
    layerCost (layer (c:=c) (b:=b) (k:=k) f op) ≤ price p w u c b d := by
  apply price_le _ _ le
  intro i
  cases i with
  | inl i =>
    rw [layer,extend_size]
    exact (sendBit_size op i).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | inr j =>
    have h (x : Key p w u c × Time b) : (selector (k:=k) f op j x).size ≤ 10 := by
      simp only [selector,both,Expr.size,extend_size]
      have := guard_size (k:=k+1) op x.1
      omega
    have hx := any_size _ h
    rw [Fintype.card_prod] at hx
    simp only [layer,either,both,Expr.size,perBit,count]
    omega

theorem start_le (e : Physical.Entry p w) (A : Pass) (i : ℕ) (le : k ≤ d) :
    layerCost (start (u:=u) (c:=c) (n:=n) (b:=b) (k:=k) e A i) ≤ price p w u c b d := by
  apply price_le _ _ le
  rintro (j|j)
  · exact (prepare_size (n:=n) e none j).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · exact Nat.zero_le _

def time (p : Profile) (w u c b d : ℕ) :=
  (d+1) * (2 * (78 * price p w u c b d)) + 234
def room (p : Profile) (w u c b d : ℕ) :=
  (d+1) * ((3 * price p w u c b d + 2) + width p w u c b d) + 11

theorem prepend_le {I : Type} {r : ℕ} {F : Pin p w u c b k → Expr I}
    {g : Fn (Pin p w u c b k) Unit} (a : Device g)
    (h : layerCost F ≤ price p w u c b d) (le : k ≤ d)
    (ht : a.gates ≤ r * (2 * (78 * price p w u c b d)) + 234)
    (hs : a.bits ≤ r * ((3 * price p w u c b d + 2) + width p w u c b d) + 11) :
    ((single F).prepend a).gates ≤ (r+1) * (2 * (78 * price p w u c b d)) + 234 ∧
    ((single F).prepend a).bits ≤ (r+1) * ((3 * price p w u c b d + 2) + width p w u c b d) + 11 := by
  have sz := pins p w u c b le
  rw [Device.prepend_bits,single_bits,Device.prepend_gates,single_gates,Nat.succ_mul r, Nat.succ_mul r]
  constructor <;> omega

theorem stage_le (ops : List (Opcode p)) (le : ops.length ≤ d) :
    (stages f c b ops).gates ≤ ops.length * (2 * (78 * price p w u c b d)) + 234 ∧
    (stages f c b ops).bits ≤ ops.length * ((3 * price p w u c b d + 2) + width p w u c b d) + 11 := by
  induction ops with
  | nil =>
    have hh : layerCost (finalGate f c b) = 3 := by
      rw [layerCost,Fintype.sum_unique,clean_cost]; rfl
    rw [stages]
    have hh2 : (single (finalGate f c b)).bits = 11 := (single_bits _).trans (by rw [hh])
    change (single (finalGate f c b)).gates ≤ _ ∧ (single (finalGate f c b)).bits ≤ _
    rw [single_gates,hh,hh2,List.length_nil, zero_mul,zero_mul,zero_add,zero_add]
    decide
  | cons op xs ih =>
    have ls := (Nat.le_succ _).trans le
    exact prepend_le _ (layer_le f op ls) ls (ih ls).1 (ih ls).2

theorem guard_le (e : Physical.Entry p w) (A : Pass) (i : ℕ)
    (ops : List (Opcode p)) (le : ops.length ≤ d) :
    (compileGuard f c b n e A i ops).gates ≤ time p w u c b d ∧
    (compileGuard f c b n e A i ops).bits ≤ room p w u c b d := by
  have h := stage_le (b:=b) (c:=c) f ops le
  obtain ⟨ht,hs⟩ := prepend_le _ (start_le (n:=n) e A i le) le h.1 h.2
  exact ⟨ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)) _),
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)) _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
