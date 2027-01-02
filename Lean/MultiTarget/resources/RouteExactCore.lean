import RouteEmbed
import StructControlTape

/-! Exact finite gate realizability with a clean encoding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def Exact (p : Profile) {I : Type} [Fintype I] (U : Unitary I) : Prop :=
  ∃ n, ∃ E : I ↪ Register p n, ∃ xs : List (Local (Header p) n),
    Along E U (Structural.Control.chain xs)

theorem Exact.restrict {U : Unitary I} {V : Unitary K} (v : Exact p V) (e : I ↪ K)
    (a : Along e U V) : Exact p U := by
  obtain ⟨n,E,xs,ok⟩ := v
  exact ⟨n,e.trans E,xs,nest (f:=e) (g:=E) a ok⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
