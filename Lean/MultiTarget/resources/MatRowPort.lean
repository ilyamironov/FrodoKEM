import MatRowCodec
import SecurityProofs.Quantum.Qrom

/-! One coherent row request. The same address and row selector are
retained under XOR. The spectator register can be entangled with both. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open QROM
open scoped Classical
noncomputable section
variable {X W : Type} {d n : ℕ}

abbrev Rows (X : Type) (d n : ℕ) := X → Fin n → Fin n → Fin (2^d)
abbrev Location (X : Type) (n : ℕ) := X × Fin n

def answer (A : Rows X d n) (a : Location X n) : Word (n*d) :=
  rowCode d n (A a.1 a.2)

def perm (A : Rows X d n) (W : Type) : Equiv.Perm (Basis (Location X n) W (n*d)) :=
  xorPerm (answer A)

theorem perm_apply (A : Rows X d n) (x : X) (i : Fin n)
    (z : Fin n → Fin (2^d)) (t : W) :
    perm A W ((x,i),rowCode d n z,t) =
      ((x,i),rowCode d n (fun j => z j ^^^ A x i j),t) := by
  rw [rowCode_xor]
  rfl

variable [Fintype X] [Fintype W]

def gate (A : Rows X d n) (W : Type) [Fintype W] :
    Ket (Location X n) W (n*d) ≃ₗᵢ[ℂ] Ket (Location X n) W (n*d) :=
  query (answer A)

theorem amplitudes (A : Rows X d n) (ψ : Ket (Location X n) W (n*d))
    (x : X) (i : Fin n) (z : Fin n → Fin (2^d)) (t : W) :
    gate A W ψ ((x,i),rowCode d n z,t) =
      ψ ((x,i),rowCode d n (fun j => z j ^^^ A x i j),t) :=
  congrArg ψ (perm_apply A x i z t)

theorem basis [DecidableEq X] [DecidableEq W] (A : Rows X d n) (x : X)
    (i : Fin n) (z : Fin n → Fin (2^d)) (t : W) (a : ℂ) :
    gate A W (EuclideanSpace.single ((x,i),rowCode d n z,t) a) =
      EuclideanSpace.single ((x,i),rowCode d n (fun j => z j ^^^ A x i j),t) a := by
  rw [gate,query_basis,rowCode_xor]
  rfl

theorem gate_twice (A : Rows X d n) (ψ : Ket (Location X n) W (n*d)) :
    gate A W (gate A W ψ) = ψ :=
  query_twice _ _

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
