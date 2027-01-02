import StructExpr
import AddressWireCost
import PhysSuffix

/-! Physical formula gate on a bank of n source bits, k workspace bits
and one output bit. Different variables may read the same input wire. -/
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

def source (k : ℕ) (src : I → Fin n) (i : I) : Fin (n+k+1) :=
  Fin.castAdd 1 (Fin.castAdd k (src i))

def target (n k : ℕ) : Fin (n+k+1) := Fin.last (n+k)

def scratch (n : ℕ) (e : Expr I) (room : 3*e.size+2 ≤ k) (i : Fin (3*e.size+2)) :
    Fin (n+k+1) :=
  Fin.castAdd 1 (Fin.natAdd n (Fin.castLE room i))

@[simp] theorem source_val (k : ℕ) (src : I → Fin n) (i : I) :
    (source k src i).val = (src i).val := rfl

@[simp] theorem target_val (n k : ℕ) : (target n k).val = n+k := rfl

@[simp] theorem scratch_val (n : ℕ) (e : Expr I) (room : 3*e.size+2 ≤ k)
    (i : Fin (3*e.size+2)) : (scratch n e room i).val = n+i.val := rfl

def block (p : Profile) (e : Expr I) (src : I → Fin n) (room : 3*e.size+2 ≤ k) :=
  StructExpr.emit (Header p) e (source k src) (target n k) (scratch n e room)

def code (p : Profile) (e : Expr I) (src : I → Fin n) (room : 3*e.size+2 ≤ k) :
    List (AddressWire.Instr p (n+k+1)) :=
  ((block p e src room).map Op.localGate).map AddressWire.Instr.legacy

def bits (k : ℕ) (x : Bits n) (b : Bool) : Bits (n+k+1) :=
  concat (concat (x,fun _ : Fin k => false),fun _ : Fin 1 => b)

def point (k : ℕ) (bus : AddressWire.Bus p) (r : Header p) (x : Bits n) (b : Bool) :
    AddressWire.Space p (n+k+1) :=
  (bus,r,bits k x b)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkGate
