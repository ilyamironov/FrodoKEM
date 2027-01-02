import PackedEvalCost
import BitDecode
import StageTests

/-! Initialize from the actual xor-offset record bank. Each selected tag bit
is a projection, a constant, or a three-input test of the two constructors
and observed bit. No search over payloads is involved. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k : ℕ}


open Hardware QuantumSparseStorage.Reversible MatrixOracle.Demand.Binary Record
abbrev HistoryPin (p : Profile) (w n : ℕ) := Fin (n * Physical.entryWidth p w)

def tap (e : Physical.Entry p w) (i : Fin n) (j : Parts p) : Expr (HistoryPin p w n) :=
  .lut (fun v _ _ => code (compress e) j ^^ v)
    (.var (finProdFinEquiv (i,project w j))) (.bit false) (.bit false)

theorem tap_ok (e : Physical.Entry p w) (x : Physical.Label p w n) (i : Fin n)
    (j : Parts p) :
    (tap e i j).eval (Physical.records e n x) =
      code (compress (Physical.history e n x i.val)) j :=
  congrFun (Record.read_eq x e i) j

def tagTest (i : Fin 4) (a b v : Bool) : Bool :=
  if a then decide (i = 3) else if b then decide (i = 2) else
    if v then decide (i = 1) else decide (i = 0)

def part (p : Profile) (i : Fin (replyWidth p)) : Option (Parts p) :=
  if i.val = 0 then some (.inl ()) else
    if h : i.val - 1 < 8*p.secBytes then
      some (.inr (.inr (.inr (.inr ⟨_,h⟩))))
    else none

theorem part_ok (a : Tag p) (i : Fin (replyWidth p)) :
    ((part p i).map (code a)).getD false = tagBit (some a) (.inr (.inr i)) := by
  cases a with
  | reply v =>
    change _ = (true :: Figure5Wire.field v)[i.val]?.getD false
    rw [← bytes_bits]
    rcases i with ⟨_|j,h⟩
    · rfl
    · by_cases e : j < 8*p.secBytes
      · simp [part,e,Record.code]
      · simp [part,e]
  | _ =>
    unfold part
    split
    · rfl
    · split <;> rfl

def tagGate (e : Physical.Entry p w) (i : Fin n) :
    TagPin p → Expr (HistoryPin p w n)
  | .inl j => .lut (tagTest j) (tap e i (.inl ())) (tap e i (.inr (.inl ())))
      (tap e i (.inr (.inr (.inl ()))))
  | .inr (.inl j) => tap e i (.inr (.inr (.inr (.inl j))))
  | .inr (.inr j) => match part p j with
    | none => .bit false
    | some t => tap e i t

theorem tagGate_ok (e : Physical.Entry p w) (x : Physical.Label p w n) (i : Fin n)
    (j : TagPin p) :
    (tagGate e i j).eval (Physical.records e n x) = tagBit (tags n x)[i.val]? j := by
  rw [Record.tag_read x e i]
  rcases j with j|j|j
  · simp only [tagGate,Expr.eval,tap_ok]
    cases compress (Physical.history e n x i.val) <;> rfl
  · rw [tagGate,tap_ok]
    cases compress (Physical.history e n x i.val) <;> rfl
  · rw [tagGate,← part_ok]
    cases part p j
    · rfl
    · exact tap_ok e x i _

theorem tagGate_size (e : Physical.Entry p w) (i : Fin n) (j : TagPin p) :
    (tagGate e i j).size ≤ 4 := by
  rcases j with j|j|j
  · exact le_rfl
  · simp [tagGate,tap,Expr.size]
  · rw [tagGate]
    cases part p j <;> simp [tap,Expr.size]

variable [NeZero u] (d : Public p u c) (e : Physical.Entry p w) (idx : Option ℕ)

def prime (n k : ℕ) : WireBit p w u c k → Expr (HistoryPin p w n)
  | .tag i b => if h : i.val < n then tagGate e ⟨_,h⟩ b else .bit false
  | i => .bit (encode d k (beginAt w u c idx []) i)

theorem prime_size (i : WireBit p w u c k) : (prime d e idx n k i).size ≤ 4 := by
  cases i with
  | tag i b =>
    rw [prime]
    split
    · exact tagGate_size e _ b
    · simp [Expr.size]
  | _ => simp [prime,Expr.size]

theorem prime_ok (x : Physical.Label p w n) (i : WireBit p w u c k) :
    (prime d e idx n k i).eval (Physical.records e n x) =
      encode d k (beginAt w u c idx (tags n x)) i := by
  cases i with
  | tag i b =>
    rw [prime]
    split
    · exact tagGate_ok e x _ b
    · rename_i h
      change false = tagBit (tags n x)[i.val]? b
      rw [List.getElem?_eq_none (by rw [tags_length]; omega)]
      rcases b with _|_|_ <;> rfl
  | _ => rfl

def selector (n : ℕ) (ops : List (Opcode p)) : Net (HistoryPin p w n) (EndPin p w u) :=
  .seq (.layer (prime d e idx n ops.length)) (layers d ops)

theorem selector_ok (ops : List (Opcode p)) (x : Physical.Label p w n) :
    (selector d e idx n ops).eval (Physical.records e n x) =
      endBit (select d ops idx x) := by
  rw [selector,Net.eval]
  have h : (Net.layer (prime d e idx n ops.length)).eval (Physical.records e n x) =
      encode d ops.length (beginAt w u c idx (tags n x)) := funext (prime_ok d e idx x)
  rw [h,layers_ok]
  · rfl
  · intro a ha
    exact (List.not_mem_nil ha).elim

def controller (n : ℕ) (ops : List (Opcode p)) : Device (selector d e idx n ops).eval :=
  (single (prime d e idx n ops.length)).prepend (device d ops)

def totalTime (p : Profile) (w u c t : ℕ) :=
  2*(78*(registerWidth p w u c t * 9)) + deviceTime p w u c t

def scratch (p : Profile) (w u c t : ℕ) :=
  3*(registerWidth p w u c t * 9) + 2 + (registerWidth p w u c t + deviceSpace p w u c t)

theorem controller_cost (n : ℕ) (ops : List (Opcode p)) (le : ops.length ≤ k) :
    (controller d e idx n ops).gates ≤ totalTime p w u c k ∧
    (controller d e idx n ops).bits ≤ scratch p w u c k := by
  have sz := register_le p w u c le
  have inpcost : layerCost (prime d e idx n ops.length) ≤ registerWidth p w u c k * 9 :=
    cost_of_size _ (b:=4) sz (prime_size d e idx)
  obtain ⟨g,b⟩ := device_cost d (w:=w) ops le
  erw [controller,Device.prepend_gates,single_gates,Device.prepend_bits,single_bits,
    totalTime,scratch]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
