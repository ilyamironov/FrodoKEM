import RouteTypes
import RoutePinsBits

/-! Each marker operand selects a bit, a constant or one three-input
multiplexer. The two slot tags are distinct. An empty slot suppresses
both the seed bit and the payload. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile}
abbrev Line (p : Profile) := Expr (Feed p)

def chooseBit (c x y : Line p) : Line p := .lut (fun a b d => if a then b else d) c x y

def ctExpr (i : Source.Position p) : Line p :=
  chooseBit (.var .active) (.var (.latch i)) (.var (.pub (.fallback i)))

def digestExpr (i : Fin (8*p.secBytes)) : Line p :=
  .var (.bank (Fin.cast (Nat.mul_comm _ _) i))

def presentBit (p : Profile) : Line p := .var (.slot (.inl ()))

def seedBit (p : Profile) : Line p :=
  chooseBit (presentBit p) (.var (.slot (.inr (.inr (.inl ()))))) (.bit false)

def rowAddr (i : Fin (addressWidth p)) : Line p := .var (.slot (.inr (.inl i)))

def whenPresent {n : ℕ} (emb : Fin (8*n) → Fin (addressWidth p)) (i : Fin (8*n)) : Line p :=
  chooseBit (presentBit p) (rowAddr (emb i)) (.bit (bytes n (Vector.replicate n 0) i))

def rowDigest (p : Profile) : Fin (8*p.secBytes) → Line p :=
  whenPresent (Fin.castAdd (8*p.secBytes + 8*p.saltBytes))

def rowMessage (p : Profile) : Fin (8*p.secBytes) → Line p :=
  whenPresent (fun i => Fin.natAdd (8*p.secBytes) (Fin.castAdd (8*p.saltBytes) i))

def rowSalt (p : Profile) : Fin (8*p.saltBytes) → Line p :=
  whenPresent (fun i => Fin.natAdd (8*p.secBytes) (Fin.natAdd (8*p.secBytes) i))

def tagExpr (a b : Line p) (dig : Fin (8*p.secBytes) → Line p)
    (s : Fin (8*p.saltBytes) → Line p) : Fin (RowCheck.tagWidth p) → Line p :=
  Fin.addCases (m:=1) (n:=1+(8*p.secBytes+8*p.saltBytes)) (fun _ => a)
    (Fin.addCases (m:=1) (n:=8*p.secBytes+8*p.saltBytes) (fun _ => b)
      (Fin.addCases (m:=8*p.secBytes) (n:=8*p.saltBytes) dig s))

def pinExpr (p : Profile) : Pin p → Expr (Feed p)
  | .hot => .var .hot
  | .request i => tagExpr (.bit true) (.bit true) digestExpr
      (fun j => ctExpr (.inr (.inr (saltIndex j)))) i
  | .stored i => tagExpr (presentBit p) (seedBit p) (rowDigest p) (rowSalt p) i
  | .digest i => digestExpr i
  | .rowDigest i => rowDigest p i
  | .matrix i j k => .var (.pub (.matrix i j k))
  | .key i j k => .var (.pub (.key i j k))
  | .left i j k => ctExpr (.inl (i,j,k))
  | .right i j k => ctExpr (.inr (.inl (i,j,k)))
  | .chunk i j k => msgChunk p (rowMessage p) i j k
  | .noise i k => leWord (fun j => .var (.reply (noiseIndex p j))) i.val k

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
