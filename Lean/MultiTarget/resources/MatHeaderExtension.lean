import PhysSuffix

/-! A one-bit answer register followed by a reusable clean comparison bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open Physical

def extend (x : Register p n) : Register p (n+1+(n+3)) :=
  Suffix.append (fun _ : Fin (n+3) => false) (Suffix.append (fun _ : Fin 1 => false) x)

theorem extend_injective (p : Profile) (n : ℕ) :
    Function.Injective (extend (p:=p) (n:=n)) := by
  intro x y h
  simp only [extend,Suffix.append,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact Prod.ext h.1 h.2.1.1

def flag (n : ℕ) : Fin (n+1+(n+3)) :=
  Fin.castAdd (n+3) (Fin.natAdd n (0 : Fin 1))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Detect
