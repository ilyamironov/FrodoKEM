import MarkGate
import MonitorBoardReply

/-! The physical formula gate toggles an arbitrary output bit, restores all
scratch wires and retains the entire header and both address buses. Its
length and tariff are linear in the expression size. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I : Type} {n k : ℕ}

open Physical.Suffix Physical.HeaderGate
open AddressWire.Install (Moves)

theorem read_source (k : ℕ) (src : I → Fin n) (x : Bits n) (b : Bool) :
    bits k x b ∘ source k src = x ∘ src := by
  funext i
  rw [Function.comp_apply,bits,source,low,low]
  rfl

theorem clean (e : Expr I) (room : 3*e.size+2 ≤ k) (x : Bits n) (b : Bool)
    (i : Fin (3*e.size+2)) : bits k x b (scratch n e room i) = false := by
  rw [bits,scratch,low,high]

@[simp] theorem read_target (k : ℕ) (x : Bits n) (b : Bool) :
    bits k x b (target n k) = b :=
  high _ (fun _ : Fin 1 => b) 0

theorem toggle (k : ℕ) (x : Bits n) (b v : Bool) :
    put (bits k x b) (target n k) v = bits k x (xor b v) := by
  funext i
  refine Fin.addCases (m:=n+k) (n:=1) ?_ ?_ i
  · intro j
    have away : Fin.castAdd 1 j ≠ target n k := by
      simp only [Ne,Fin.ext_iff,Fin.val_castAdd,target_val]
      omega
    rw [other _ _ away,bits,bits,low,low]
  · intro j
    have eq : Fin.natAdd (n+k) j = target n k := by
      simp only [Fin.ext_iff,Fin.val_natAdd,target_val]
      omega
    rw [eq,put_here,read_target,read_target]

variable (e : Expr I) (src : I → Fin n) (room : 3*e.size+2 ≤ k)

theorem moves (h : PrivateCoins.Tape p) (T : Table p) (bus : AddressWire.Bus p)
    (r : Header p) (x : Bits n) (b : Bool) :
    Moves (Assembly.gate h T (AddressWire.run (code p e src room))) (point k bus r x b)
      (point k bus r x (xor b (e.eval (x ∘ src)))) := by
  have step : Moves (Assembly.gate h T (UniformGate.block ((block p e src room).map Op.localGate)))
      (r,bits k x b) (r,bits k x (xor b (e.eval (x ∘ src)))) := by
    intro ψ
    have move := StructExpr.ok e (source k src) (target n k) (scratch n e room)
      (by intro i; simp only [Ne,Fin.ext_iff,source_val,target_val]; omega)
      (by intro i j; simp only [Ne,Fin.ext_iff,source_val,scratch_val]; omega)
      (by intro j; simp only [Ne,Fin.ext_iff,target_val,scratch_val]; omega)
      (by intro i j eq; apply Fin.ext; simpa only [Fin.ext_iff,scratch_val,Nat.add_right_inj] using eq)
      (r,bits k x b) (clean e room x b) ψ
    dsimp only at move
    rw [read_source,toggle] at move
    rw [Structural.Control.block_eq]
    exact move
  exact step.along (AddressWire.legacy_ok _ h T bus)

theorem seeded {t : ℕ} (coin : Coins p t) (T : Table p) :
    (AddressWire.compile coin (code p e src room)).run T =
      Assembly.gate (PrivateCoins.eval coin) T (AddressWire.run (code p e src room)) := by
  rw [code,AddressWire.compiled_legacy,AddressWire.legacy_run]
  rfl

theorem cost (p : Profile) (e : Expr I) (src : I → Fin n) (room : 3*e.size+2 ≤ k)
    (fee x y : ℕ) :
    (code p e src room).length ≤ 78*(2*e.size+1) ∧
    AddressWire.charge fee (code p e src room) ≤ 78*(2*e.size+1) ∧
    (AddressWire.run (code p e src room)).weighted x y 0 = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [code,List.length_map,List.length_map]
    exact StructExpr.length_le ..
  · apply Nat.le_of_succ_le_succ
    change AddressWire.bill fee (code p e src room) ≤ _+1
    rw [code,AddressWire.legacy_charge,Structural.Control.physical_eq]
    exact Nat.add_le_add_right (StructExpr.gates_le _ _ _ _ _ _) 1
  · rw [code,AddressWire.legacy_run,Program.weighted_reserve]
    induction block p e src room with
    | nil => rfl
    | cons g gs ih =>
      change 0+(UniformGate.block (gs.map Op.localGate)).weighted x y 0 = 0
      rw [ih]

theorem no_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (code p e src room)).calls = 0 ∧
    (AddressWire.compile coin (code p e src room)).queries = 0 := by
  rw [Program.weighted_calls,AddressWire.queries]
  exact ⟨(cost p e src room t 1 0).2.2,(cost p e src room t 0 1).2.2⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkGate
