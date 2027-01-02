import ReserveWord

/-! Counts for the front of the interpreter before installation on a
binary register. A fixed node denotes an abstract unitary. Its tariff
must still account for the actual local implementation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open Coherent Coherent.Synth
open SynthField.Response (Addr Buf)
open FreeDetect (Port clear)
variable {u c d t : ℕ} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c]
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q)
    (z : Packet p u c) (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k)
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "S" => Coherent.Synth.Stack p w u q k l
local notation "P" => Coherent.Synth.Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)
open Wide.Common.Direct (expandStep)
open WidePort.Sparse
local notation "gr" => grow (p:=p) (u:=u) w q k l le
local notation "heldLen" => List.length (Held.middle p w q k)
local notation "moves" => Held.moves q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)

local notation "pre" => Free.prefixGate cx w q k l le z ok hk

theorem prefix_trace :
    traceP pre = List.replicate 2 false ++ List.replicate 10 true := by
  have heldOnly : (held p w u q k l).weighted 0 1 0 = 0 := by
    rw [held_price]; simp
  have endOnly : (Finish.program cx w q k l le z ok hk).weighted 0 1 0 = 0 := by
    rw [Finish.program,read3_price]
  rw [Free.prefixGate,trace_move,trace_reserve,trace_reserve,trace_reserve,freeFront,
    traceP,traceP,traceP,trace_shared,Shared.Circuit.reserve_queries,
    Shared.Circuit.reserve_queries,Shared.Circuit.reserve_queries,grow_queries,
    trace_reserve,trace_reserve,trace_private _ heldOnly,trace_private _ endOnly,
    held_price,Finish.program,read3_price]
  simp only [Nat.mul_zero,Nat.add_zero]
  rfl

theorem prefix_price (v x y : ℕ) :
    (pre).weighted v x y = 10*v + 2*x + ((gr).locals + heldLen + 4)*y := by
  rw [Free.prefixGate,FreeDetect.move_price]
  simp only [Program.weighted_reserve,freeFront]
  change ((((gr).reserve (Port p)).reserve (Port p)).reserve (Port p)).charge x y +
    (((held p w u q k l).reserve (Port p)).reserve (Port p)).weighted v x y +
    (Finish.program cx w q k l le z ok hk).weighted v x y = _
  erw [Shared.Circuit.reserve_charge,Shared.Circuit.reserve_charge,Shared.Circuit.reserve_charge,
    Program.weighted_reserve,Program.weighted_reserve,held_price,Finish.program,read3_price,
    Shared.Circuit.price,grow_queries,Shared.classicalWork]
  ring

def prefixFixed (p : Profile) (w q : ℕ) :=
  Coherent.Synth.blocks p w q + Held.moves q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) + 4

theorem prefix_bound (v x y : ℕ) :
    (pre).weighted v x y ≤ 10*v + 2*x + prefixFixed p w q*y := by
  rw [prefix_price]
  have bound := circuit_count cx w q k l le (Finish.empty p) z ok hk (fun _ _ => false)
  let f := Coherent.Synth.runFront cx w q k l le (Finish.empty p) z ok hk
  change 1+(((f.reserve D).reserve (SynthScan.Scratch p M)).locals +
    (Coherent.Synth.scan cx w q k l le (Finish.empty p) z hk).locals + 1) ≤ _ at bound
  rw [Shared.Circuit.reserve_locals,Shared.Circuit.reserve_locals] at bound
  have front : (gr).locals ≤ f.locals := by
    change (gr).locals ≤ (gr).locals +
      (Coherent.Synth.route (u:=u) w q k l le (Finish.empty p) reads (request w)).locals + 1
    omega
  have lim : heldLen ≤ moves := Held.middle_cost p w q k
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  unfold prefixFixed
  omega

theorem prefix_poly (p : Profile) {W Q : ℕ → ℕ} (hw : Poly W) (hq : Poly Q) :
    Poly fun i => prefixFixed p (W i) (Q i) := by
  have hs := Poly.const (8*p.seedSEBytes)
  have hf := Poly.const (8*p.secBytes)
  have hz := Poly.const (8*p.saltBytes)
  have hr := Poly.const (rowBits p)
  have ha := Poly.const (Figure5LimitedEncoding.bits p)
  have blocks := Coherent.Synth.count_poly hs hf hz hr ha hw hq
  have held := (BitSparse.Read.polynomial ((Poly.const 2).mul (hq.add hq))
    (hf.add (hf.add hz)) hs hf (Poly.const (portWidth p)) ha
    (Poly.const 0) hw (Poly.const 1) (Poly.const 1)).2.1
  exact (blocks.add held).add (Poly.const 4)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
