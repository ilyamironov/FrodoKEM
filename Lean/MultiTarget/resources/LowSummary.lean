import LowTests
import LowHeightBound
import RouteCircuit
import LowExprCode
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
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

variable {p : Profile} {u n k : ℕ}

/-- These fixed expressions are evaluated one at a time in the same stack. -/
def probe (p : Profile) : Fin 3 → Expr (Pin p)
  | 0 => (test p).ask
  | 1 => (test p).matchesRow
  | _ => (test p).ciphertext

theorem depth_bound (p : Profile) (r : Fin 3) : height (probe p r) ≤ 11238 := by
  obtain ⟨ha,hm,hc⟩ := profile_depth p
  fin_cases r
  · exact ha.trans (by decide)
  · exact hm.trans (by decide)
  · exact hc

def summary (p : Profile) (x : Fin u × Pin p → Bool) (r : Fin u × Fin 3) :=
  (probe p r.2).eval (fun t => x (r.1,t))

theorem summary_ok (x : Fin u × Pin p → Bool) :
    (expression tests u).eval (summary p x) = (formula p u).eval x := by
  apply Bool.eq_iff_iff.mpr
  exact (expression_iff tests (fun i r => summary p x (i,r))).trans
    (expression_iff (test p) (fun i t => x (i,t))).symm

theorem summary_size (u : ℕ) : (expression tests u).size ≤ 2*u^2 + 5*u + 1 := by
  apply (expression_size tests u).trans
  simp only [bound,tests,Expr.size]
  exact le_of_eq (by ring)

def visits (u : ℕ) := (List.finRange u).flatMap (fun i => (List.finRange 3).map (Prod.mk i))

theorem visits_nodup (u : ℕ) : (visits u).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

theorem visits_all (r : Fin u × Fin 3) : r ∈ visits u :=
  List.mem_product.mpr ⟨List.mem_finRange r.1,List.mem_finRange r.2⟩

theorem visits_length (u : ℕ) : (visits u).length = u * 3 := by
  change (List.finRange u ×ˢ List.finRange 3).length = _
  rw [List.length_product,List.length_finRange,List.length_finRange]

/-- Only the stack and summary destinations must be injective. Input
wires need not be distinct. Both passes of the outer circuit share tmp. -/
structure Board (p : Profile) (u n k : ℕ) where
  input : Fin u × Pin p → Fin n
  bit : Fin u × Fin 3 → Fin n
  out : Fin n
  stack : Fin k → Fin n
  bits : Function.Injective bit
  fresh : Function.Injective stack
  apart : ∀ a b, input a ≠ bit b
  clean : ∀ a i, input a ≠ stack i
  sep : ∀ a, input a ≠ out
  free : ∀ b i, bit b ≠ stack i
  far : ∀ b, bit b ≠ out
  endFree : ∀ i, out ≠ stack i
  depth : 4*11238 ≤ k
  width : 3*(2*u^2+5*u+1)+2 ≤ k

variable (B : Board p u n k)

def frames (r : Fin 3) (i : Fin (4 * height (probe p r))) :=
  B.stack (Fin.castLE ((Nat.mul_le_mul_left 4 (depth_bound p r)).trans B.depth) i)

def aux (i : Fin (3*(expression tests u).size+2)) :=
  B.stack (Fin.castLE ((Nat.add_le_add_right (Nat.mul_le_mul_left 3 (summary_size u)) 2).trans B.width) i)

def checkBit (r : Fin u × Fin 3) : List (AddressWire.Instr p n) :=
  ((Low.emit (Header p) (probe p r.2) (fun t => B.input (r.1,t))
    (B.bit r) (frames B r.2)).map Op.localGate).map AddressWire.Instr.legacy

def compute := (visits u).flatMap (checkBit B)
def decideHit := Route.place p (expression tests u) B.bit B.out (aux B)
def mark := compute B ++ decideHit B ++ compute B

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
