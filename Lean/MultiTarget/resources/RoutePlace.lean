import MarkGateVerified
import MarkAlphabet

/-! Emit a formula directly at the supplied common-register addresses.
Source bits may be shared. Only the scratch region must start clean. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open NormalForm.BitCircuit Physical.HeaderGate
open AddressWire.Install (Moves)
open StructExpr (Good location root)
open private MarkGate.complete from MarkAlphabet
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {I : Type} {n : ℕ} (p : Profile) (e : Expr I) (s : I → Fin n) (t : Fin n)
  (tmp : Fin (3*e.size+2) → Fin n)

def place : List (AddressWire.Instr p n) :=
  ((StructExpr.emit (Header p) e s t tmp).map Op.localGate).map AddressWire.Instr.legacy

theorem place_length : (place p e s t tmp).length ≤ 78*(2*e.size+1) := by
  rw [place,List.length_map,List.length_map]
  exact StructExpr.length_le ..

variable (d : ∀ i, s i ≠ t) (away : ∀ i j, s i ≠ tmp j)
  (far : ∀ j, t ≠ tmp j) (inj : Function.Injective tmp)

include d away far inj in
theorem place_elementary : ∀ g ∈ place p e s t tmp, MarkGate.Elementary g := by
  let B := location e s t tmp
  have atPos (j : ℕ) (hj : j ≤ B.cap) :
      B.pos j = tmp ⟨j,Nat.lt_succ_of_le hj⟩ := by
    simp only [B,location,dite_eq_left (show j < 3*e.size+2 from Nat.lt_succ_of_le hj)]
  have h : Good B := by
    refine ⟨d,?_,?_,?_⟩
    · intro i j hj; rw [atPos j hj]; exact away _ _
    · intro j hj; rw [atPos j hj]; exact (far _).symm
    · intro i j hi hj ne
      rw [atPos i hi,atPos j hj]
      exact inj.ne (fun he => ne (congrArg Fin.val he))
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact MarkGate.complete p h e (by simp [B,location,root]) v hv

variable {p}

include d away far inj in
theorem place_moves (h : PrivateCoins.Tape p) (T : Table p)
    (x : AddressWire.Space p n) (clean : ∀ j, x.2.2 (tmp j) = false) :
    Moves (Assembly.gate h T (AddressWire.run (place p e s t tmp))) x
      (x.1,x.2.1,put x.2.2 t (e.eval (x.2.2 ∘ s))) := by
  have step : Moves (Assembly.gate h T
      (UniformGate.block ((StructExpr.emit (Header p) e s t tmp).map Op.localGate)))
      x.2 (x.2.1,put x.2.2 t (e.eval (x.2.2 ∘ s))) := by
    intro ψ
    rw [Structural.Control.block_eq]
    exact StructExpr.ok e s t tmp d away far inj x.2 clean ψ
  exact step.along (AddressWire.legacy_ok _ h T x.1)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
