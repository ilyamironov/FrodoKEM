import ReaderFront
import ReaderGuardCount
import ReaderCompare
import ReaderCellRank

/-! A record check is a fixed comparison after relocation. Only the
selection and reply offsets move with the work bank. -/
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
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w q d : ℕ}
  {U W C : ℕ → ℕ} {k t : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

namespace History
open Record

def shifts : Parts p → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

theorem project_decompose (w : ℕ) (z : Parts p) :
    (project w z).val = (project 0 z).val + (if shifts z then w else 0) := by
  rcases z with _|_|_|j|j
  · rfl
  · rfl
  · rfl
  · change 1+(1+(Source.frameWidth p+(w+1)+j.val)) =
      1+(1+(Source.frameWidth p+(0+1)+j.val))+w
    omega
  · let m := QuantumSparseStorage.SlotGates.addressWidth p
    change 1+(1+(Source.frameWidth p+(w+1)+(1+m))+j.val) =
      1+(1+(Source.frameWidth p+(0+1)+(1+m))+j.val)+w
    omega

def compareTag (v : Source.Adaptive.Readout.Tag p) : Expr (Parts p) :=
  eqBit (anyOf fun z => .lut (fun b _ _ =>
    decide ((code (.reply (Stage.blank p)) z ^^ b) ≠ code v z)) (.var z) (.bit false) (.bit false)) false

def atBit (p : Profile) (w u c base i : ℕ) (z : Parts p) : ℕ :=
  base + (Fintype.card (PortBit p w u c) + ((project w z).val + Physical.entryWidth p w*i))

theorem compareTag_eq {n : ℕ} (i : Fin n) (base : ℕ) (v : Source.Adaptive.Readout.Tag p) :
    plan p (atBit p w u c base i.val) (compareTag v) =
    plan p (Device.consecutive base) (eqBit (anyOf
      (neq (u:=u) (c:=c) (Stage.empty p w) i v)) false) := by
  simp only [compareTag,eqBit,plan,plan_anyOf,neq]
  rfl

variable (a : Source.Family p U W) (sz : Sizes U C)
  (base : Counter (packetInput p U C true) d t)
  (i : Counter (packetInput p U C true) d k)

def wire (z : Parts p) : Counter (packetInput p U C true) d (fun n x r =>
    atBit p (W n) (U n) (C n) (t n x r) (k n x r) z) :=
  let width := frontWork (C:=C) a d
  let offset := (Counter.const (project 0 z).val).add
    ((Read.const (shifts z)).chooseCounter width (Counter.const 0))
  let stride := (Counter.const (Physical.entryWidth p 0)).add width
  (base.add ((portCount a sz d).add (offset.add (stride.mul i)))).congr (by
    intro n x r _
    rw [atBit,project_decompose (W n) z,
      show Physical.entryWidth p 0 + W n = Physical.entryWidth p (W n) by
        unfold Physical.entryWidth; omega])

def scanTag (v : Source.Adaptive.Readout.Tag p) : Located p U C d :=
  .ofScan (fixedFormula p (src:=fun n x r => atBit p (W n) (U n) (C n) (t n x r) (k n x r))
    (wire a sz base i) (compareTag v))

def entry (v : Option (Source.Adaptive.Readout.Tag p)) : Located p U C d :=
  let inside := match v with
    | some z => scanTag a sz base i z
    | none => Streaming.Formula.Item.bit (zero:=missing p) (formulaGates p) (Read.const false)
  .choose (Read.lt i (Counter.unary a.boundGen 2)) inside
    (.bit (formulaGates p) (Read.const (decide (v = none))))

theorem entry_eq (v : Option (Source.Adaptive.Readout.Tag p)) (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :
    (entry a sz base i v).val n x r =
      plan p (Device.consecutive (t n x r))
        (Record.check (n:=2*a.uniform.time n) (u:=U n) (c:=C n)
          (Stage.empty p (W n)) (k n x r) v) := by
  simp only [entry,Streaming.Formula.Item.choose,Streaming.Formula.Item.ofScan,
    decide_eq_true_eq,Record.check]
  by_cases h : k n x r < 2*a.uniform.time n
  · rw [ite_eq_left h,dite_eq_left h]
    cases v with
    | none => rfl
    | some z => exact compareTag_eq ⟨_,h⟩ _ z
  · rw [ite_eq_right h,dite_eq_right h]
    rfl

def bank : Located p U C d :=
  let width := Counter.const (input:=packetInput p U C true) (d:=d)
    (Fintype.card (Option (Source.Adaptive.Readout.Tag p)))
  .bind (readValue (Option (Source.Adaptive.Readout.Tag p)) (i.mod width)) (entry a sz base (i.div width))

theorem bank_eq (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ)
    (j : ℕ) (v : Option (Source.Adaptive.Readout.Tag p))
    (eq : k n x r = Rank.position v + Fintype.card (Option (Source.Adaptive.Readout.Tag p))*j) :
    (bank a sz base i).val n x r =
      plan p (Device.consecutive (t n x r))
        (Record.check (n:=2*a.uniform.time n) (u:=U n) (c:=C n) (Stage.empty p (W n)) j v) := by
  let m := Fintype.card (Option (Source.Adaptive.Readout.Tag p))
  have h : Rank.position v < m := Rank.position_lt v
  have he : k n x r % m = Rank.position v := by
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have hj : k n x r / m = j := by
    rw [eq,Nat.add_mul_div_left _ _ (by omega : 0 < m),Nat.div_eq_of_lt h,zero_add]
  simp only [bank,Streaming.Formula.Item.bind,Streaming.Formula.Item.ofScan]
  rw [entry_eq,he,hj,valueAt_pos]

end History
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
