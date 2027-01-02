import SynthQuery
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize Step)
open Wide.Common (layout)
open Wide.Common.Direct (execute)
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ}
    (coin : Coins p t) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "H" => PrivateCoins.eval coin
local notation "E" => layout cx w q S l le
local notation "B" => 2*(q+q)+1
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c] (z : Packet p u c) (ok : BitRecord.Select.Aligned cx)
    (hk : SynthField.need p w ≤ k)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "K" => Stack p w u q k l
local notation "P" => Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)

open WidePort.Sparse.Turn (sizeBound)
open Wide.Common.Direct (limit expandStep)
open Figure5LimitedEncoding (bits)
open BitSparse (portBits)

def localCount (seed field salt row addr w q : ℕ) :=
  let e := sizeBound seed field salt row addr w q 1 false
  let r := sizeBound seed field salt row addr w q 0 true
  (e+r)*(17*portBits seed field row addr+15+1) + 6*(2*(q+q)+2)+18

def blocks (p : Profile) (w q : ℕ) :=
  localCount (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p) (bits p) w q

theorem route_count (test : Pulse.Output p w u → Bool) (s : Step p w d) :
    (route w q k l le coin test s).locals ≤
      limit s q * (Wide.expansion p+1)+4+2*(s.commands.map Placement.expansions).sum := by
  rw [route,Shared.Circuit.Predicate.control_locals,calls]
  exact Nat.add_le_add_right (Wide.Common.Direct.local_limit w q k l le coin s) _

theorem scan_count :
    (scan cx w q k l le coin z hk).locals = 6*(2*(q+q)+2)+5 := by
  change (probe cx w q k l coin z).locals + (1 + (probe cx w q k l coin z).locals) = _
  unfold probe Shared.Circuit.locals
  rw [SynthScan.probe_charge]
  ring

/-- Structural size only. The predicate-selected local unitary has its
own implementation cost and is counted here as one node. -/
theorem circuit_count (f : J → F) :
    (circuit cx w q k l le coin z ok hk f).locals ≤ blocks p w q := by
  let C := runFront cx w q k l le coin z ok hk
  change 1 + (((C.reserve (Val (addressWidth p) → Bool)).reserve
    (SynthScan.Scratch p M)).locals + (scan cx w q k l le coin z hk).locals + 1) ≤ _
  rw [Shared.Circuit.reserve_locals,Shared.Circuit.reserve_locals,scan_count]
  let e : Step p w d := expandStep p w d
  let r : Step p w d := request w
  let f₁ := route (u:=u) w q k l le coin expands e
  let f₂ := route (u:=u) w q k l le coin reads r
  have he : f₁.locals ≤ limit e q * (Wide.expansion p+1)+4+2*1 :=
    route_count w q k l le coin expands e
  have hr : f₂.locals ≤ limit r q * (Wide.expansion p+1)+4+2*0 :=
    route_count w q k l le coin reads r
  have hc : C.locals = f₁.locals + f₂.locals + 1 := rfl
  have bound : blocks p w q =
      (limit e q + limit r q)*(Wide.expansion p+1) + 6*(2*(q+q)+2)+18 := by
    rw [Wide.expansion,BitSparse.port_bits]
    rfl
  rw [hc,bound,Nat.add_mul]
  omega

theorem count_poly {s f z r a w q : ℕ → ℕ}
    (hs : Poly s) (hf : Poly f) (hz : Poly z) (hr : Poly r) (ha : Poly a)
    (hw : Poly w) (hq : Poly q) :
    Poly fun i => localCount (s i) (f i) (z i) (r i) (a i) (w i) (q i) := by
  have zero := Poly.const 0
  have one := Poly.const 1
  have two := Poly.const 2
  have hp := ((one.add (hs.add hs)).add hr).add (ha.add hf)
  have e := (WidePort.Sparse.Turn.poly_upper hs hf hz hr ha hw hq one zero zero (fun _ => false)).1
  have c := (WidePort.Sparse.Turn.poly_upper hs hf hz hr ha hw hq zero zero zero (fun _ => true)).1
  exact ((((e.add c).mul ((((Poly.const 17).mul hp).add (Poly.const 15)).add one)).add
    ((Poly.const 6).mul ((two.mul (hq.add hq)).add two))).add (Poly.const 18))

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
