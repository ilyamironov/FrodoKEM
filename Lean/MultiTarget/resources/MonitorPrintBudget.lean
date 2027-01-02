import MonitorPrintDetector
import AddressPrintBridgeCost

/-! Finite state count plus printing time for an entire detection.
The same bound applies to an indexed probe and the terminal decision.
The source packet and register contents never enter the bound. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open AddressWire.Print (meter meter_congr meter_append Bound loopFee loop_poly lookupH lookupPrice
  lookup_poly lookupH_le)
open Figure5LimitedEncoding (bits)
open Demand.Binary (stride)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

section
variable {X : ℕ → Type} {input : ∀ i, X i → List Bool} {d : ℕ}
    {u v : ∀ i, X i → List ℕ → List Bool}

structure Estimate (s : UniformCircuit.Routine.Streaming.Script input d u) where
  fee : ℕ → ℕ → ℕ
  bound : ∀ i R, meter s i R ≤ fee i R
  poly : ∀ {R : ℕ → ℕ}, Poly R → Poly fun i => fee i (R i)

namespace Estimate
variable {s : UniformCircuit.Routine.Streaming.Script input d u}
    {t : UniformCircuit.Routine.Streaming.Script input d v}

def append (a : Estimate s) (b : Estimate t) : Estimate (s.append t) where
  fee i R := a.fee i R + b.fee i R
  bound i R := (meter_append _ _ _ _).le.trans (Nat.add_le_add (a.bound i R) (b.bound i R))
  poly h := (a.poly h).add (b.poly h)

def reindex (a : Estimate s) (e : ∀ i R, meter t i R = meter s i R) : Estimate t where
  fee := a.fee
  bound i R := (e i R).le.trans (a.bound i R)
  poly := a.poly

def congr (a : Estimate s) (e : ∀ i x r, r.length = d → u i x r = v i x r) :
    Estimate (s.congr e) := a.reindex (fun _ _ => rfl)

/-- A user loop is paid for once per digest, with the reserve adjusted
for both loop registers. The cost of the packet slice is in the row. -/
def users {U : ℕ → ℕ} (g : Box.Unary U) (b : UniformCircuit.Routine.Streaming.Script input (d+2) u) :
    Estimate (Script.forSize g b) :=
  let c := Counter.unary (input:=input) (d:=d) g 1
  { fee := fun i R =>
      let k := c.time i R
      loopFee (c.program (α:=Bool)).states k R (meter b i (Script.loopSize k R))
    bound := by
      intro i R
      rw [Script.forSize,meter_congr,meter,Script.forCounter_states,Script.forCounter_time]
      unfold loopFee Script.loopStates Script.loopTime Script.loopCost
      dsimp only [meter,c]
      have a := Nat.le_add_right b.states (b.time i (Script.loopSize (c.time i R) R))
      have l := Nat.le_add_left (b.time i (Script.loopSize (c.time i R) R)) b.states
      gcongr
    poly := by
      intro R h
      have k := c.poly h
      have r := (((Poly.const 2).mul k).add (Poly.const 2)).add h
      exact loop_poly (Poly.const _) k h ((Poly.const b.states).add (b.poly r)) }

section
variable {n : ℕ} {values : Fin n → ∀ i, X i → List ℕ → ℕ}
    (c : ∀ j, Counter input d (values j))

def states := Finset.univ.sup fun j => ((c j).program (α:=Bool)).states
def clock (i R : ℕ) := Finset.univ.sup fun j => (c j).time i R

theorem clock_poly {R : ℕ → ℕ} (h : Poly R) : Poly fun i => clock c i (R i) :=
  finite_max_cost _ (fun j i => (c j).time i (R i)) (fun j => (c j).poly h)

private theorem column (j : Fin n) (i R : ℕ) :
    Bound (c j) i R (states c) (clock c i R) :=
  ⟨Finset.le_sup (f:=fun j => ((c j).program (α:=Bool)).states) (Finset.mem_univ j),
   Finset.le_sup (f:=fun j => (c j).time i R) (Finset.mem_univ j)⟩
end

private theorem enlarge {v : ∀ i, X i → List ℕ → ℕ} {c : Counter input d v}
    {i R s k t l : ℕ} (h : Bound c i R s k) (a : s ≤ t) (b : k ≤ l) : Bound c i R t l :=
  ⟨h.1.trans a,h.2.trans b⟩

/-- Two passes over the answer pins and one private query bracketed
by two traversals of the address pins, in the actual bit encoding. -/
def raw {p : Profile} {W : ℕ → ℕ}
    (src : ∀ i, X i → List ℕ → Fin (bits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))
    (dst : ∀ i, X i → List ℕ → (Fin (p.secBytes*8) ↪ Fin (W i+1)))
    (out : ∀ j, Counter input d (fun i x r => (dst i x r j).val)) :
    Estimate (lookupH (p:=p) src ctrl dst out) where
  fee i R := lookupPrice (bits p) (p.secBytes*8) (stride p)
    (states ctrl + states out) (clock ctrl i R + clock out i R) R
  bound i R := lookupH_le (p:=p) src ctrl dst out i R _ _
    (fun j => enlarge (column ctrl j i R) (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (fun j => enlarge (column out j i R) (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  poly h := lookup_poly (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _)
    ((clock_poly ctrl h).add (clock_poly out h)) h

end Estimate
end

section
variable {p : Profile} {V O : ℕ → ℕ} (x : Input)
    (f : ∀ i, Fin (Loader.width x i+1) ↪ Fin (V i+1))
    (eq : ∀ i j, (f i j).val = O i + j.val)
    (offset : Counter (PacketBits x.p x.u x.c) 1 (fun i _ _ => O i))

def localBudget (g : PulseEmit.Program x.p x.u x.c (Loader.width x))
    (b : Indexed (PacketBits x.p x.u x.c) 1 (missing x.p) (fun i z r => (g i z r).map fields)) :
    Estimate (localAt x f eq offset g b) where
  fee := emitCost (placeIndex f eq offset g b)
  bound := emitAt_bound f eq offset g b
  poly := emitCost_poly _

def digestBudget : Estimate (loadAt x f eq offset) := by
  unfold loadAt
  exact (Estimate.users _ _).congr _

variable [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]

def bridgeBudget : Estimate (bridgeAt x f eq offset) := by
  unfold bridgeAt
  exact (Estimate.raw (p:=x.p) _ _ _ _).congr _

def completionBudget : Estimate (afterAt x f eq offset) := by
  unfold afterAt
  let addr := localBudget x f eq offset (Address.program x) (Address.reader x 1)
  let test := localBudget x f eq offset (Decision.program x) (Decision.reader x 1)
  exact ((addr.append (bridgeBudget x f eq offset)).append test).congr _

end

variable {p : Profile} {U C W : ℕ → ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
open Free.Compact.Detector (wires wires_val offsetExpr)

section
variable {V O : ℕ → ℕ}
    (f : ∀ i, Fin (Loader.width (ofFamily a sz) i+1) ↪ Fin (V i+1))
    (eq : ∀ i j, (f i j).val = O i + j.val)
    (offset : Counter (PacketBits p U C) 1 (fun i _ _ => O i))
    (probe : Bool)

def preparationBudget : Estimate (prepareAt a sz f eq offset probe) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  letI : ∀ i, NeZero ((X).c i) := hc
  let start := digestBudget X f eq offset
  let ctrl := localBudget X f eq offset (Selector.ControlRow.localGates a sz probe)
    (Slim.controlIndex a sz probe)
  let tr := localBudget X f eq offset (Transform.program X) (Transform.reader X 1)
  unfold prepareAt
  exact ((start.append ctrl).append tr).congr _

def wiredBudget : Estimate (wiredAt a sz f eq offset probe) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  letI : ∀ i, NeZero ((X).c i) := hc
  unfold wiredAt
  exact ((preparationBudget a sz f eq offset probe).append
    (completionBudget X f eq offset)).congr _

end

/-- The sum of the six independently bounded pieces. The four local
readers use the same placed-gate tariff, including their offset tests. -/
def detectorBudget (probe : Bool) : Estimate (detector a sz probe) := by
  unfold detector
  exact (wiredBudget a sz (wires a sz) (wires_val a sz)
    (Address.number X 1 (offsetExpr p)) probe).congr _

theorem detector_bound (probe : Bool) (i R : ℕ) :
    (detector a sz probe).states + (detector a sz probe).time i R ≤
      (detectorBudget a sz probe).fee i R :=
  (detectorBudget a sz probe).bound i R

theorem detector_poly (probe : Bool) {R : ℕ → ℕ} (h : Poly R) :
    Poly fun i => (detectorBudget a sz probe).fee i (R i) :=
  (detectorBudget a sz probe).poly h

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
