import SelectWriteWires
import AddressWireCost

/-! Apply the same operation to each physical time position. Only the
enabled slot is changed, even when other records have arbitrary contents. -/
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

namespace Board
variable (B : Board n m b d) (p : Profile) (f : Format m b)

def one (i : Fin d) :=
  (UniformGate.Placement.lift (B.wires i)
    ((cell p f i).map Op.localGate)).map AddressWire.Instr.legacy

def program := (List.finRange d).flatMap (B.one p f)

theorem run_one (h : Tape p) (T : Table p) (i : Fin d)
    (bus : AddressWire.Bus p) (r : Header p) (v : Bits n)
    (h₀ : v B.tmp₀ = false) (h₁ : v B.tmp₁ = false)
    (x : Bits m) (rows : Fin d → Bits b) :
    Moves (gate h T (AddressWire.run (B.one p f i))) (bus,B.data r v x rows)
      (bus,B.data r v x (if v B.op && v (B.time i) then changeRow f i x rows else rows)) := by
  let gs := (cell p f i).map Op.localGate
  have step : Moves (gate h T (block gs)) (marked r x rows (v B.op) (v (B.time i)))
      (marked r x (if v B.op && v (B.time i) then changeRow f i x rows else rows)
        (v B.op) (v (B.time i))) := by
    intro ψ
    rw [block_eq]
    exact cell_moves f i r x rows _ _ ψ
  have move := step.along (UniformGate.Placement.along h T (B.wires i) v gs)
  rw [B.placed i r v h₀ h₁,B.placed i r v h₀ h₁] at move
  exact move.along (AddressWire.legacy_ok _ h T bus)

theorem run_sweep (h : Tape p) (T : Table p)
    (bus : AddressWire.Bus p) (r : Header p) (v : Bits n)
    (h₀ : v B.tmp₀ = false) (h₁ : v B.tmp₁ = false)
    (x : Bits m) (rows : Fin d → Bits b) (j : ℕ)
    (hot : ∀ i, (v B.op && v (B.time i)) = decide (i.val = j)) :
    Moves (gate h T (AddressWire.run (B.program p f))) (bus,B.data r v x rows)
      (bus,B.data r v x (if hj : j < d then changeRow f ⟨j,hj⟩ x rows else rows)) := by
  have idle (ys : List (Fin d)) (skip : ∀ i ∈ ys, i.val ≠ j) (a : Fin d → Bits b) :
      Moves (gate h T (AddressWire.run (ys.flatMap (B.one p f)))) (bus,B.data r v x a)
        (bus,B.data r v x a) := by
    induction ys with
    | nil => exact fun _ => rfl
    | cons i l ih =>
      have step := B.run_one p f h T i bus r v h₀ h₁ x a
      rw [hot,decide_eq_false (skip i List.mem_cons_self)] at step
      rw [List.flatMap_cons,AddressWire.run_append]
      exact step.next (ih (fun t ht => skip t (List.mem_cons_of_mem _ ht)))
  split
  · rename_i hj
    let i : Fin d := ⟨j,hj⟩
    obtain ⟨l,t,eq⟩ := List.append_of_mem (List.mem_finRange i)
    have nodup := List.nodup_finRange d
    rw [eq,List.nodup_append] at nodup
    have a : ∀ k ∈ l, k.val ≠ j := fun k hk e =>
      nodup.2.2 k hk i List.mem_cons_self (Fin.ext e)
    have b : ∀ k ∈ t, k.val ≠ j := fun k hk e =>
      (List.nodup_cons.mp nodup.2.1).1 ((show k = i from Fin.ext e) ▸ hk)
    have step := B.run_one p f h T i bus r v h₀ h₁ x rows
    rw [hot,decide_eq_true (show i.val = j from rfl),ite_eq_left rfl] at step
    rw [program,eq,List.flatMap_append,List.flatMap_cons,AddressWire.run_append,AddressWire.run_append]
    exact (idle l a rows).next (step.next (idle t b _))
  · rename_i hj
    exact idle _ (fun i _ => by omega) rows

/-- A disabled sweep is independent of the entire time bank. -/
theorem disabled (h : Tape p) (T : Table p)
    (bus : AddressWire.Bus p) (r : Header p) (v : Bits n)
    (h₀ : v B.tmp₀ = false) (h₁ : v B.tmp₁ = false) (off : v B.op = false)
    (x : Bits m) (rows : Fin d → Bits b) :
    Moves (gate h T (AddressWire.run (B.program p f))) (bus,B.data r v x rows)
      (bus,B.data r v x rows) := by
  have step := B.run_sweep p f h T bus r v h₀ h₁ x rows d
    (fun i => by rw [off,Bool.false_and,decide_eq_false (by omega)])
  rwa [dite_eq_right (Nat.lt_irrefl d)] at step

theorem seeded {t : ℕ} (c : Coins p t) (T : Table p) :
    (AddressWire.compile c (B.program p f)).run T =
      gate (PrivateCoins.eval c) T (AddressWire.run (B.program p f)) := by
  unfold program
  induction List.finRange d with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,AddressWire.compile_append,AddressWire.run_append,ih,
      one,AddressWire.compiled_legacy,AddressWire.legacy_run]
    rfl

end Board

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
