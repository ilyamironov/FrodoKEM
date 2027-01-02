import FlatVerified
import FreePrice
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! A middle language exposing *every* oracle invocation. The only local
operations in this language are table-independent isometries. Their cost
is accounted for separately from elementary gates. -/

variable {p : Profile} {w : ℕ} {K : Type} [Fintype K]

inductive Item (K : Type) [Fintype K] where
  | fixed (U : Unitary K)
  | ask (secret : Bool)

namespace Item

def useGate (q : Bool → Unitary K) : Item K → Unitary K
  | .fixed U => U
  | .ask b => q b

def eval (q : Bool → Unitary K) : List (Item K) → Unitary K
  | [] => LinearIsometryEquiv.refl ℂ _
  | x::xs => (useGate q x).trans (eval q xs)

theorem eval_append (q : Bool → Unitary K) (xs ys : List (Item K)) :
    eval q (xs ++ ys) = (eval q xs).trans (eval q ys) := by
  induction xs with
  | nil => ext ψ i; rfl
  | cons x xs ih =>
    rw [List.cons_append,eval,eval,ih]
    ext ψ i
    rfl

def adj : Item K → Item K
  | .fixed U => .fixed U.symm
  | .ask b => .ask b

def rev (xs : List (Item K)) := xs.reverse.map adj

theorem eval_rev (q : Bool → Unitary K) (self : ∀ b, q b = (q b).symm) (xs : List (Item K)) :
    eval q (rev xs) = (eval q xs).symm := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one : eval q [adj x] = (useGate q x).symm := by
      cases x with
      | fixed U => rfl
      | ask b => exact self b
    rw [show rev (x::xs) = rev xs ++ [adj x] by simp [rev],eval_append,ih,one,eval,
      LinearIsometryEquiv.symm_trans]

def calls (xs : List (Item K)) : List Bool :=
  xs.filterMap (fun x => match x with | .fixed _ => none | .ask b => some b)

theorem calls_append (xs ys : List (Item K)) : calls (xs ++ ys) = calls xs ++ calls ys :=
  List.filterMap_append

theorem calls_rev (xs : List (Item K)) : calls (rev xs) = (calls xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show rev (x::xs) = rev xs ++ [adj x] by simp [rev],calls_append,ih,
      show x::xs = [x] ++ xs from rfl,calls_append,List.reverse_append]
    cases x <;> rfl

end Item

def call (p : Profile) (w : ℕ) (b : Bool) : AddressWire.Instr p w :=
  if b then .queryH else .queryT

def logicalAt (h : Tape p) (T : Table p) (w : ℕ) (b : Bool) :=
  gate h T (call p w b).lower

def seededAt {t : ℕ} (coin : Coins p t) (T : Table p) (w : ℕ) (b : Bool) :=
  (AddressWire.physical coin (call p w b)).run T

theorem logical_self (h : Tape p) (T : Table p) (w : ℕ) (b : Bool) :
    logicalAt h T w b = (logicalAt h T w b).symm := by
  have e := (call p w b).dagger_run h T
  cases b <;> exact e

theorem seeded_self {t : ℕ} (coin : Coins p t) (T : Table p) (w : ℕ) (b : Bool) :
    seededAt coin T w b = (seededAt coin T w b).symm := by
  have e := AddressWire.physical_adjoint coin T (call p w b)
  cases b <;> exact e


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
