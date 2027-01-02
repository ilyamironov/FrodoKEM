import DirectColumns
import DirectPrinterCost

/-! Accounting for arbitrary decoded flows, independent of the example
printer. Prices refer to the program produced by the original parser. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

namespace Flow

def queries : Flow w → ℕ
  | .finish _ => 0
  | .apply .expand a => a.queries + 1
  | .apply (.action _) a | .observe _ _ a => a.queries

def localCount : Flow w → ℕ
  | .finish _ => 0
  | .apply .expand a => a.localCount
  | .apply (.action _) a => a.localCount + 1
  | .observe _ .had a => a.localCount + 16
  | .observe _ .flip a => a.localCount + 2

theorem counts (a : Flow w) :
    a.queries ≤ a.cost ∧ a.localCount + a.queries ≤ 16*a.cost := by
  induction a with
  | finish => exact ⟨le_rfl,le_rfl⟩
  | apply g a ih => cases g <;> simp only [queries,localCount,cost] <;> omega
  | observe i b a ih => cases b <;> simp only [queries,localCount,cost] <;> omega

open Physical
variable (p : Profile) (v x y : ℕ)

theorem price (a : Flow w) (f : Fin a.count → Fin k) :
    ((a.emit p k f).map (Series.toll v x y)).sum = a.queries*x + a.localCount*y := by
  induction a with
  | finish => simp [emit,queries,localCount]
  | apply g a ih =>
    rw [emit_apply p k g a f,List.map_cons,List.sum_cons]
    erw [ih f]
    cases g with
    | action g =>
      change y + _ = _
      rw [queries,localCount]; ring
    | expand =>
      change x + _ = _
      rw [queries,localCount]; ring
  | observe i b a ih =>
    rw [emit_observe p k i b a f,List.map_cons,List.sum_cons,List.map_append,List.sum_append,Series.local_price,ih]
    cases b with
    | had =>
      change y + (15*y + _) = _
      rw [queries,localCount]; ring
    | flip =>
      change y + (1*y + _) = _
      rw [queries,localCount]; ring

theorem charged (a : Flow w) (g t : ℕ) :
    ((parse (Board.wires p w a.count (g+g)) (encode p g a)).compile t).program.weighted v x y =
      a.queries*x + (a.localCount+20*g+7)*y := by
  rw [encode,Assembler.parse_emit,Assembly.Script.compile_cost,Assembler.script]
  have tail : (block (Board.listing p (g+g) (Board.room p w a.count (g+g)) a).tail).weighted v x y = y := rfl
  rw [tail,Series.block_price]
  simp only [Board.listing,List.map_replicate,List.sum_replicate,Nat.nsmul_eq_mul,List.length_replicate]
  erw [price p v x y a (Fin.castAdd (1+Board.room p w a.count (g+g)+1)),
    Series.padding p v x y (Fin.last (Board.wires p w a.count (g+g)))]
  ring

theorem length_bound (a : Flow w) (g : ℕ) :
    (encode p g a).length ≤ (3*Board.wires p w a.count (g+g)+6)*(16*a.cost+(g+g)+1) := by
  apply (Assembler.emit_le _).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  simp only [Assembler.size,Board.listing,List.length_nil,List.map_replicate,
    List.sum_replicate,Nat.nsmul_eq_mul,Segment.size,Nat.zero_add,Nat.add_zero,Nat.mul_one]
  exact Nat.add_le_add_right (length p _ a _) _

end Flow
variable {users work : ℕ → ℕ} (f : Source.Family p users work)
  [∀ n, NeZero (users n)] (keys : ∀ n, Fin (users n) → Pub p)
  (a : ∀ n, Flow (work n))
  (ok : ∀ n, Flow.decode (f.code n (keys n)) (start p (work n) (users n)) = some (a n))

include ok in
theorem flow_cost (n : ℕ) : (a n).cost ≤ f.uniform.time n :=
  (Flow.decoded (Classical.arbitrary (Table p)) _ _ _ (ok n)).2.trans (f.uniform.length n (keys n))

include ok in
theorem size_poly :
    Poly (fun n => Board.wires p (work n) (a n).count (f.uniform.time n + f.uniform.time n)) ∧
    Poly (fun n => (encode p (f.uniform.time n) (a n)).length) := by
  have t := f.uniform.polynomial
  have c : Poly (fun n => (a n).cost) := t.of_le (flow_cost f keys a ok)
  have d := c.of_le (fun n => (a n).count_le)
  have room := Physical.allocated_poly p f.width_poly (Poly.const (QuantumSparseStorage.SlotGates.addressWidth p))
    ((Poly.const 2).mul (t.add t)) d (Poly.const 0)
  have width : Poly (fun n => Board.wires p (work n) (a n).count (f.uniform.time n + f.uniform.time n)) :=
    ((Poly.const (Translate.spill p)).add (f.width_poly.add (Poly.const 1))).add
      (d.add ((Poly.const 1).add room))
  exact ⟨width,((((Poly.const 3).mul width).add (Poly.const 6)).mul
    ((((Poly.const 16).mul c).add (t.add t)).add (Poly.const 1))).of_le
      (fun n => (a n).length_bound p _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Direct
