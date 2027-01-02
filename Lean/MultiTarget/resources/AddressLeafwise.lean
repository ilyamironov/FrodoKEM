import AddressLimit
import AddressTerminal
namespace Frodo.Security.SeedOnly.UniformGate.AddressLimit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins RewindAmplify Assembly
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

open MatrixOracle.BitContract
variable {I : Type} [Fintype I]
    (e : I → Register p (w+1)) (inj : Function.Injective e)
    (clean : ∀ i, addr (e i).1 = blank p) (i₀ : I)
    (f : Program p I → List (Op p (w+1)))

/- The lower bound is additive because the specified compiler emits a
separate list for each lookup, including occurrences under adjoints. -/
include inj clean i₀ in
theorem leafwise (a : Program p I) (ok : Free.Lower.Ready e f a) :
    a.calls * (privateCount p - 1) ≤ (Free.Lower.code f a).length := by
  induction a with
  | block => simp only [Program.calls,zero_mul,Nat.zero_le]
  | lookup view enc =>
    rw [Program.calls,one_mul,← private_count]
    have bound := private_ready e inj clean i₀ f view enc ok
    change _ ≤ (f (.lookup view enc)).length
    omega
  | seq a b l r =>
    have h : Free.Lower.Ready e f a ∧ Free.Lower.Ready e f b := ok
    rw [Program.calls,Free.Lower.code_seq,List.length_append,Nat.add_mul]
    exact Nat.add_le_add (l h.1) (r h.2)
  | inverse a ih =>
    rw [Program.calls,Free.Lower.code_inverse,daggerBlock,List.length_map,List.length_reverse]
    exact ih ok

open Assembler
theorem ins_floor (xs : List (Op p (w+1))) : 2*xs.length ≤ (ins xs).length := by
  have minOp (g : Op p (w+1)) : 2 ≤ (instruction g).length := by
    cases g with
    | localGate l => cases l <;> simp [instruction,issue]
    | tap => simp [instruction,issue]
    | drive s => cases s <;> simp [instruction,issue]
    | shared | privateHash => exact le_rfl
  induction xs with
  | nil => exact le_rfl
  | cons g xs ih =>
    have := minOp g
    rw [List.length_cons,ins,List.flatMap_cons,List.length_append]
    unfold ins at ih
    omega

theorem tail_floor (l : Listing p w) : 2*l.tail.length + 1 ≤ (emit l).length := by
  have := ins_floor l.tail
  simp only [Assembler.emit,List.length_append,List.length_cons,List.length_nil]
  omega

def exponent (p : Profile) := (8*p.n+64)*p.d + (8*p.saltBytes + 8*p.secBytes)

theorem private_floor (p : Profile) : 2^exponent p ≤ privateCount p - 1 := by
  unfold privateCount privateRows exponent
  apply Nat.le_sub_of_add_le
  have h : 0 < 2^(128 + 8*p.n*p.d) := Nat.pow_pos (by decide)
  rw [Nat.add_comm _ 1]
  exact Nat.add_le_add h (Nat.le_add_left _ _)

end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit
