import MonitorAssemble
import MonitorPrintIndexed

/-! A binary printer for register transfers. Addresses come from counters
on the input tape. Even for an empty interval there is no lookup table
indexed by the contents of a quantum register. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open AddressWire (Instr)
open AddressWire.Binary (encode encode_append)
open AddressWire.Factory (Block)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n d : ℕ} {U C W : ℕ → ℕ}
local notation "In" => PacketBits p U C
variable {v u : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}
    {m : ℕ → ℕ}

def wire (w i : ℕ) : Fin (w+1) := if h : i < w then ⟨i,by omega⟩ else 0

theorem wire_val (h : n < w) : (wire w n).val = n := by rw [wire,dite_eq_left h]

def address (width : Counter In d (fun i _ _ => W i)) (a : Counter In d v) :
    Counter In d (fun i z r => (wire (W i) (v i z r)).val) :=
  ((Read.lt a width).chooseCounter a (Counter.const 0)).congr (by
    intro i z r _
    simp only [wire,decide_eq_true_eq]
    split <;> rfl)

def flip (p : Profile) (w i : ℕ) : Block p w :=
  [.legacy (.localGate (.x (wire w i)))]
def copy (p : Profile) (w i j : ℕ) : Block p w :=
  [.legacy (.localGate (.cx (wire w i) (wire w j)))]
def exchange (p : Profile) (w i j : ℕ) : Block p w :=
  copy p w i j ++ copy p w j i ++ copy p w i j

def flipPrint (width : Counter In d (fun i _ _ => W i)) (a : Counter In d v) :
    Script In d (fun i z r => encode (flip p (W i) (v i z r))) :=
  MonitorPrint.emit (W:=W) (g:=fun i z r => [.x (wire (W i) (v i z r))])
    (Indexed.single (address width a) (Counter.const 0) (Counter.const 0)
      (Read.const (Assembler.literal (p:=p) .flip)))

def copyPrint (width : Counter In d (fun i _ _ => W i)) (a : Counter In d v) (b : Counter In d u) :
    Script In d (fun i z r => encode (copy p (W i) (v i z r) (u i z r))) :=
  MonitorPrint.emit (W:=W) (g:=fun i z r => [.cx (wire (W i) (v i z r)) (wire (W i) (u i z r))])
    (Indexed.single (address width a) (address width b) (Counter.const 0)
      (Read.const (Assembler.literal (p:=p) .cx)))

def lane (swap : Bool) (p : Profile) (w i j : ℕ) :=
  if swap then exchange p w i j else copy p w i j

def lanePrint (swap : Bool) (width : Counter In d (fun i _ _ => W i))
    (a : Counter In d v) (b : Counter In d u) :
    Script In d (fun i z r => encode (lane swap p (W i) (v i z r) (u i z r))) := by
  cases swap
  · exact copyPrint width a b
  · exact (((copyPrint width a b).append (copyPrint width b a)).append (copyPrint width a b)).congr
      (by intros; simp only [lane,ite_true,exchange,encode_append])

def bank (swap : Bool) (p : Profile) (w x y n : ℕ) : Block p w :=
  (List.ofFn fun j : Fin n => lane swap p w (x+j.val) (y+j.val)).flatten

theorem encoded (swap : Bool) (p : Profile) (w x y n : ℕ) :
    (List.ofFn fun j : Fin n => encode (lane swap p w (x+j.val) (y+j.val))).flatten =
      encode (bank swap p w x y n) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [bank,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Fin.val_succ,encode_append]
    unfold bank at ih
    simp only [show ∀ (a : ℕ) (j : Fin n), a+(j.val+1) = a+1+j.val from fun _ _ => by omega]
    exact congrArg (_ ++ ·) (ih (x+1) (y+1))

def bankPrint (swap : Bool) (width : Counter In d (fun i _ _ => W i))
    (a : Counter In d v) (b : Counter In d u) (count : Counter In d (fun i _ _ => m i)) :
    Script In d (fun i z r => encode (bank swap p (W i) (v i z r) (u i z r) (m i))) :=
  let j := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  (Script.each count (g:=fun i z r k => encode (lane swap p (W i) (v i z r+k) (u i z r+k)))
    (lanePrint swap width.weaken.weaken (a.weaken.weaken.add j) (b.weaken.weaken.add j))
    (by intros;rfl)).congr (by intros; exact encoded ..)

def start (p : Profile) (w x : ℕ) (xs : List ℕ) : Block p w :=
  xs.flatMap (fun j => flip p w (x+j))

def startPrint (width : Counter In d (fun i _ _ => W i)) (a : Counter In d v) :
    (xs : List ℕ) → Script In d (fun i z r => encode (start p (W i) (v i z r) xs))
  | [] => Script.fixed []
  | j::js =>
    ((flipPrint width (a.add (Counter.const j))).append (startPrint width a js)).congr
      (by intros; simp only [start,List.flatMap_cons,encode_append])

theorem bank_cons (s : Bool) (p : Profile) (w x y n : ℕ) :
    bank s p w x y (n+1) = lane s p w x y ++ bank s p w (x+1) (y+1) n := by
  simp only [bank,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Fin.val_succ,Nat.add_zero,
    show ∀ (a : ℕ) (j : Fin n), a+(j.val+1) = a+1+j.val from fun _ _ => by omega]

theorem bank_length (s : Bool) (p : Profile) (w x y n : ℕ) :
    (bank s p w x y n).length = (if s then 3 else 1)*n := by
  induction n generalizing x y with
  | zero => simp [bank]
  | succ n ih =>
    rw [bank_cons,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    cases s <;> rfl

theorem start_length (p : Profile) (w x : ℕ) (xs : List ℕ) :
    (start p w x xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a l h =>
    rw [start,List.flatMap_cons,List.length_append,← start,h,List.length_cons,Nat.add_comm];rfl

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
