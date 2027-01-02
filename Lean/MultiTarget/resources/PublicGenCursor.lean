import PublicGenExtract

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 130000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! The compact cursor lies immediately after the active bit. Offsets here
are measured from its first wire. Only the initial positions in the four
one-hot banks are set. The reply, skip, and latch banks start clear. -/
namespace Selector
open UniformCircuit.Routine.Streaming
open Source.Adaptive

def cursorBit (w j : ℕ) : Bool :=
  decide (j = 0 ∨ j = w+1 ∨ j = 2*(w+1) ∨ j = 3*(w+1))

theorem cursorBit_index {p : Profile} {w u : ℕ} [NeZero u] (b : Compact.Bit p w u) :
    cursorBit w (Compact.index p w u b).val = Compact.bits (Source.start p w u) b := by
  cases b with
  | target j =>
    change cursorBit w j.val = decide (j = 0)
    simp only [cursorBit,decide_eq_decide,Fin.ext_iff,Fin.val_zero]
    omega
  | left j =>
    change cursorBit w (w+1+j.val) = decide (j = 0)
    simp only [cursorBit,decide_eq_decide,Fin.ext_iff,Fin.val_zero]
    omega
  | right j =>
    change cursorBit w (w+1+(w+1+j.val)) = decide (j = 0)
    simp only [cursorBit,decide_eq_decide,Fin.ext_iff,Fin.val_zero]
    omega
  | user j =>
    change cursorBit w (w+1+(w+1+(w+1+j.val))) = decide (j = 0)
    simp only [cursorBit,decide_eq_decide,Fin.ext_iff,Fin.val_zero]
    omega
  | reply j =>
    change cursorBit w (w+1+(w+1+(w+1+(u+j.val)))) = false
    simp only [cursorBit,decide_eq_false_iff_not]
    have := NeZero.ne u
    omega
  | skip =>
    change cursorBit w (w+1+(w+1+(w+1+(u+(Source.replyWidth p+0))))) = false
    simp only [cursorBit,decide_eq_false_iff_not]
    have := NeZero.ne u
    omega
  | latch j =>
    change cursorBit w (w+1+(w+1+(w+1+(u+(Source.replyWidth p+
      (1+(Compact.position p j).val)))))) = false
    simp only [cursorBit,decide_eq_false_iff_not]
    omega

variable (x : Input)
local notation "In" => PacketBits x.p x.u x.c
variable {d : ℕ} {v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}

private def atOffset (idx : Counter In d v) (offset : Expr) :
    Read In d (fun i z r => decide (v i z r = offset.eval x i)) :=
  let h := Address.number x d offset
  (((Read.lt idx h).pair (Read.lt h idx)).map (fun a => !(a.1 || a.2))).congr (by
    intro i z r _
    apply Bool.eq_iff_iff.mpr
    simp
    omega)

def cursorRead (idx : Counter In d v) :
    Read In d (fun i z r => cursorBit (x.w i) (v i z r)) :=
  let a := atOffset x idx 0
  let b := atOffset x idx (Expr.w+1)
  let c := atOffset x idx (2*(Expr.w+1))
  let e := atOffset x idx (3*(Expr.w+1))
  ((a.pair (b.pair (c.pair e))).map (fun z => z.1 || (z.2.1 || (z.2.2.1 || z.2.2.2)))).congr
    (by intro i z r _
        apply Bool.eq_iff_iff.mpr
        simp only [cursorBit,Bool.or_eq_true,decide_eq_true_eq]
        rfl)

theorem cursorRead_eq [∀ i, NeZero (x.u i)] (_idx : Counter In d v)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
    (b : Compact.Bit x.p (x.w i) (x.u i))
    (hj : v i z r = (Compact.index x.p (x.w i) (x.u i) b).val) :
    cursorBit (x.w i) (v i z r) = Compact.bits (Source.start x.p (x.w i) (x.u i)) b := by
  rw [hj]
  exact cursorBit_index b

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
