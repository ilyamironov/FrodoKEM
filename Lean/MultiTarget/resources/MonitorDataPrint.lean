import MonitorDataPhase

/-! A depth-zero printer producing three elementary operations per data
wire. Its two ranges are the instruction target field and the work bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle
open Frodo.KEM (Profile)
open PublicGen MatrixOracle.Packed UniformCircuit.Routine.Streaming
open AddressWire.Binary (encode encode_append)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} {d : ℕ} {m : ℕ → ℕ}
local notation "In" => PacketBits p U C
variable {v u : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}
local notation "at₀" => Traces.wire

def markPrint (width : Counter In d (fun i _ _ => W i)) (a : Counter In d v) (b : Counter In d u) :
    Script In d (fun i z r => encode (mark p (W i) (v i z r) (u i z r))) :=
  MonitorPrint.emit (W:=W) (g:=fun i z r =>
    [.ccx (at₀ (W i) (v i z r)) (at₀ (W i) (u i z r)) (Fin.last (W i))])
    (Indexed.single (Traces.address width a) (Traces.address width b) width
      (Read.const (Assembler.literal (p:=p) .ccx)))

def turnPrint (width : Counter In d (fun i _ _ => W i)) :
    Script In d (fun i _ _ => encode (turn p (W i))) :=
  MonitorPrint.emit (W:=W) (g:=fun i _ _ => [.t (Fin.last (W i))])
    (Indexed.single width (Counter.const 0) (Counter.const 0)
      (Read.const (Assembler.literal (p:=p) .t)))

def onePrint (width : Counter In d (fun i _ _ => W i)) (a : Counter In d v) (b : Counter In d u) :
    Script In d (fun i z r => encode (one p (W i) (v i z r) (u i z r))) :=
  (((markPrint width a b).append (turnPrint width)).append (markPrint width a b)).congr
    (by intros;rw [one,encode_append,encode_append])

theorem stripe_encoded (p : Profile) (w x y n : ℕ) :
    (List.ofFn fun j : Fin n => encode (one p w (x+j.val) (y+j.val))).flatten =
      encode (stripe p w x y n) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [stripe_cons,encode_append,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,
      show ∀ (a : ℕ) (j : Fin n), a+(j.val+1) = a+1+j.val from fun _ _ => by omega]
    exact congrArg (_ ++ ·) (ih (x+1) (y+1))

def stripePrint (width : Counter In d (fun i _ _ => W i))
    (a : Counter In d v) (b : Counter In d u) (count : Counter In d (fun i _ _ => m i)) :
    Script In d (fun i z r => encode (stripe p (W i) (v i z r) (u i z r) (m i))) :=
  let j := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  (Script.each count (g:=fun i z r k => encode (one p (W i) (v i z r+k) (u i z r+k)))
    (onePrint width.weaken.weaken (a.weaken.weaken.add j) (b.weaken.weaken.add j))
    (by intros;rfl)).congr (by intros; exact stripe_encoded ..)

def targetOffset (p : Profile) := Routing.right p + (20 + (4*Expr.q+1))
def dataOffset (p : Profile) := Detector.offsetExpr p + (Expr.port + Expr.seed)

variable (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "X" => ofFamily a sz

def engine : Engine a sz := by
  letI : ∀ i, NeZero ((X).u i) := hu
  exact ⟨fun i _ => stripe p (placeWidth a sz i) ((targetOffset p).eval X i)
    ((dataOffset p).eval X i) (W i + 1),
    stripePrint (Address.number X 0 (placementExpr p)) (Address.number X 0 (targetOffset p))
      (Address.number X 0 (dataOffset p)) (m:=fun i => W i+1) (Address.number X 0 (Expr.w+1))⟩

theorem engine_length (i : ℕ) (z : Packet p (U i) (C i)) :
    ((engine a sz).code i z).length = 3*(W i+1) :=
  stripe_length _ _ _ _ _

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
