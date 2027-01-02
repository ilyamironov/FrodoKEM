import PublicGenAddress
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
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Public generation of the private-request address. The only variable
fan-in is the user multiplexer. Read its leaves with a bounded loop
over the actual digest bank on the board. -/
namespace Address
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.PackedDetector (A)
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan plan_disj formulaGates)
open Formula (Scanned)

inductive Part (p : Profile) where
  | bank (j : Fin (p.secBytes*8))
  | fixed (j : Static p)
  | literal (b : Bool)

def enable (p : Profile) : Static p := .inr (Source.Adaptive.Readout.Record.L _ (0 : Fin 1))
def parts (p : Profile) : List (Part p) :=
  List.ofFn Part.bank ++
  List.ofFn (fun j : Fin (8*p.secBytes) =>
    .fixed (.inr (Source.Adaptive.Readout.Record.R 1 (Source.Adaptive.Readout.Record.R (8*p.secBytes) (Source.Adaptive.Readout.Record.L (8*p.saltBytes) j))))) ++
  List.ofFn (fun i : Fin (p.saltBytes * 8) =>
    .fixed (.inl (.inr (.inr (finProdFinEquiv.symm i)))))

def Part.gate {p : Profile} (w u : ℕ) : Part p → WideRead.Gate p w u
  | .bank j => WideRead.bankMux j
  | .fixed j => .var (pin j)
  | .literal b => .bit b

theorem parts_data (p : Profile) (w u : ℕ) :
    WideRead.data p w u = (parts p).map (Part.gate w u) := by
  simp only [parts,List.map_append,List.map_ofFn]
  rfl

def payload {p : Profile} (j : Fin (A p)) :=
  ((parts p)[j.val]?).getD (.literal (decide (j.val = (parts p).length)))

theorem gate_eq {p : Profile} (w u : ℕ) (j : Fin (A p)) :
    WideRead.address (w:=w) (u:=u) j =
      Source.Adaptive.Readout.Packed.Mux (.var (pin (enable p)))
        ((payload j).gate w u) (.bit (privateAddr p (WideRead.dummy p) j)) := by
  unfold WideRead.address payload
  simp only [parts_data,List.length_map]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h,List.getElem_map]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

variable (x : Input) [∀ i, NeZero (x.u i)]
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p

def number (d : ℕ) (e : Expr) : Counter In d (fun i _ _ => e.eval x i) :=
  (Counter.unary (e.gen x).generate 1).congr (by intros; rw [one_mul])

def fixed {d : ℕ} (j : Static x.p) : Scanned In d Z (fun i z _ =>
    plan x.p (pos x i z) (.var (pin j))) :=
  (Scanned.leaf G (zero:=Z) ((number x d fixedBase).add (Counter.const (Rank.position j)))).congr
    (by intro i z r _; rw [plan,fixed_eq])

def mux {d : ℕ} (b : Fin (x.p.secBytes*8)) : Scanned In d Z (fun i z _ =>
    plan x.p (pos x i z) (WideRead.bankMux b)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let usr := Scanned.leaf G (zero:=Z) ((number x (d+2) userBase).add idx)
  let key := Scanned.leaf G (zero:=Z) ((number x (d+2) first).add
    ((Counter.const b.val).add ((Counter.const (x.p.secBytes*8)).mul idx)))
  let test := Scanned.lut G (Read.const (fun a b _ => a && b)) usr key
    (Scanned.bit G (Read.const false))
  (Scanned.vector G (number x d Expr.u) test).congr (by
    intro i z r _
    rw [WideRead.bankMux,plan_disj,Formula.vector,List.finRange,List.map_ofFn]
    apply congrArg (Formula.disj G)
    apply congrArg List.ofFn
    funext j
    simp only [Source.Adaptive.Readout.both,plan,user_eq,digest_eq]
    rfl)

def part {d : ℕ} (v : Part x.p) : Scanned In d Z (fun i z _ =>
    plan x.p (pos x i z) (v.gate (x.w i) (x.u i))) :=
  match v with
  | .fixed j => fixed x j
  | .bank j => mux x j
  | .literal b => Scanned.bit G (Read.const b)

def address {d : ℕ} (b : Fin (A x.p)) : Scanned In d Z (fun i z _ =>
    plan x.p (pos x i z) (WideRead.address b)) :=
  (Scanned.lut G (Read.const (fun a b c => if a then b else c))
    (fixed (d:=d) x (enable x.p)) (part x (payload b))
    (Scanned.bit G (Read.const (privateAddr x.p (WideRead.dummy x.p) b)))).congr
    (by intro i z r _; rw [gate_eq]; rfl)

end Address
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
