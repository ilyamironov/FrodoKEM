import FreePrinted
import FreeCosted
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [NeZero (caps j)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Printed
def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) : Assembly.Script p Z :=
  let pkt := (data,MatrixOracle.registered A data.keys)
  script a sz j pkt (interpreter a j cap pkt)

theorem build_eq : build a sz j = builder a j cap := by
  funext A data
  dsimp only [build]
  rw [script_eq,builder,executable]

theorem corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz j) := by
  rw [build_eq]
  exact Free.corresponds a j cap base

section
variable {r x y : ℕ → ℕ}
local notation "usr" => PublicGen.ofFamily a sz
local notation "t" => fun i => Primitive.depth (users i) (a.uniform.time i) (r i)

/-- Publicly sized families. The full monitor is charged by private
primitive, shared query and fixed node. The two binary printers carry
their separate generation, parsing and physical-block accounts. -/
theorem preservation [∀ i, NeZero (caps i)] {X : Type} (base : X → Ietf.Primitives)
    (hr : Poly r) (hx : Poly x) (hy : Poly y) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz i)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly fun i => Primitive.charge p (widths i) (users i) (caps i) (a.uniform.time i) (r i) (x i) (y i)) ∧
    (Poly fun i => Primitive.space p (widths i) (users i) (caps i) (a.uniform.time i) (r i)) ∧
    (Poly fun i => PublicGen.Loader.time usr i ((t) i)) ∧
    (Poly fun i => PublicGen.Loader.space usr i ((t) i)) ∧
    Poly (@PublicGen.Address.time usr hu) ∧ Poly (@PublicGen.Address.space usr hu) := by
  obtain ⟨pu,pc⟩ := sz.polynomial
  obtain ⟨pt,ps,_⟩ := Primitive.polynomial («P»:=fun _ => p) a.width_poly pu pc
    a.uniform.polynomial hr hx hy (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _)
  have td := Primitive.depth_poly pu a.uniform.polynomial hr
  obtain ⟨tt,ts,_⟩ := PublicGen.Loader.polynomial (PublicGen.fixed_input usr) td

  obtain ⟨atime,aspace,_⟩ := @PublicGen.Address.polynomial usr hu
  exact ⟨fun i => corresponds a sz i base,a.preservation pu,pt,ps,tt,ts,atime,aspace⟩
end
end Printed
end
end Frodo.Security.SeedOnly.UniformGate.Free
