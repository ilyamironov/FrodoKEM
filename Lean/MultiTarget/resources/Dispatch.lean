import PrepLift
import ControlLines
import Polynomial

/-! Synchronized coherent control. The program tree is independent of the
history value. Each test reads one history wire and enables a fixed gate.
The private and shared oracle calls are common instructions. -/
namespace Frodo.Security.SeedOnly.PrivateCoins
open Frodo Figure5Expansion QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500
set_option linter.unusedSectionVars false

inductive Dispatch (p : Profile) (Y I : Type) [Fintype I] (w : ℕ) : Type 1
  | common (a : Program p I)
  | enable (wire : Fin w) (U : Unitary I)
  | seq (a b : Dispatch p Y I w)
  | inverse (a : Dispatch p Y I w)

namespace Dispatch
variable {p : Profile} {Y I : Type} [Fintype Y] [Fintype I] {w : ℕ}

def switch (bit : Bool) (U : Unitary I) : Unitary I :=
  if bit then U else LinearIsometryEquiv.refl ℂ _

/-- This interpretation fixes a particular history for reasoning about
the original branches. The compiler below does not unroll those branches. -/
def atBits (bits : Fin w → Bool) : Dispatch p Y I w → Program p I
  | .common a => a
  | .enable wire U => .block (.fixed (switch (bits wire) U))
  | .seq a b => .seq (a.atBits bits) (b.atBits bits)
  | .inverse a => .inverse (a.atBits bits)

def compile (code : Y ↪ (Fin w → Bool)) : Dispatch p Y I w → Program p (Y × I)
  | .common a => a.reserve Y
  | .enable wire U => .block (.fixed (act fun y => switch (code y wire) U))
  | .seq a b => .seq (a.compile code) (b.compile code)
  | .inverse a => .inverse (a.compile code)

variable (d : Dispatch p Y I w) (code : Y ↪ (Fin w → Bool)) (h : Tape p) (T : Table p)

theorem compile_run :
    ((d.compile code).lower h).run T =
      act (fun y => ((d.atBits (code y)).lower h).run T) := by
  induction d with
  | common a => exact a.reserve_run Y h T
  | enable => rfl
  | seq a b ha hb =>
    simp only [compile,atBits,Program.lower,Shared.Circuit.run,ha,hb]
    apply LinearIsometryEquiv.ext
    intro v
    ext ⟨y,i⟩
    rfl
  | inverse a ih =>
    simp only [compile,atBits,Program.lower,Shared.Circuit.run,ih]
    rfl

theorem row_run (v : State (Y × I)) (y : Y) :
    Control.row (((d.compile code).lower h).run T v) y =
      ((d.atBits (code y)).lower h).run T (Control.row v y) := by
  rw [compile_run,Control.row_act]

def calls : Dispatch p Y I w → ℕ
  | .common a => a.calls
  | .enable _ _ => 0
  | .seq a b => a.calls + b.calls
  | .inverse a => a.calls

def queries (h : Tape p) : Dispatch p Y I w → ℕ
  | .common a => (a.lower h).queries
  | .enable _ _ => 0
  | .seq a b => a.queries h + b.queries h
  | .inverse a => a.queries h

def locals (h : Tape p) : Dispatch p Y I w → ℕ
  | .common a => (a.lower h).locals
  | .enable _ _ => 1
  | .seq a b => a.locals h + b.locals h
  | .inverse a => a.locals h

theorem compile_calls : (d.compile code).calls = d.calls := by
  induction d with
  | common a => exact a.reserve_calls Y
  | enable => rfl
  | seq a b ha hb => rw [compile,Program.calls,calls,ha,hb]
  | inverse a ih => exact ih

theorem compile_queries : ((d.compile code).lower h).queries = d.queries h := by
  induction d with
  | common a => exact a.reserve_queries Y h
  | enable => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse a ih => exact ih

theorem compile_locals : ((d.compile code).lower h).locals = d.locals h := by
  induction d with
  | common a => exact a.reserve_locals Y h
  | enable => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inverse a ih => exact ih

theorem compile_charge (queryPrice gatePrice : ℕ) :
    ((d.compile code).lower h).charge queryPrice gatePrice =
      Shared.classicalWork (d.queries h) (d.locals h) queryPrice gatePrice := by
  rw [Shared.Circuit.price,compile_queries,compile_locals]

/-- A bounded-width injective encoding is part of the interface. The
read-only register stays in that encoding throughout the program. -/
theorem width (I : Type) [Fintype I] {Y : Type} [Fintype Y] {w : ℕ}
    (code : Y ↪ (Fin w → Bool)) :
    Storage.bits (Y × I) ≤ w + Storage.bits I := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add,Fintype.card_prod]
  exact Nat.mul_le_mul
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ((Storage.encoding Y w).mp ⟨code⟩))
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)

end Dispatch
end
end Frodo.Security.SeedOnly.PrivateCoins
