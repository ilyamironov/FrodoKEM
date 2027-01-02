import MonitorLegacyRows
import WideLimits

/-! A transition-restricted printer for the existing wide register.
All five scripts use the same packet, register and replay implementation.
Changing the printer leaves the entire gate stream unchanged, so the
exhaustive initialization cost remains visible in the bounds. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

open MatrixOracle.Detect
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (ins literal)
open Routed (ScriptAt)

namespace Restricted

def indexed : Routed.IndexedBlocks (blocks a sz) where
  start := initialScript a sz
  boot := steps a sz (fun _ => .boot) (Focus.Guard.Restricted.readers a sz).boot
  pre := steps a sz (fun r => .pre (atReg 3 r)) (Focus.Guard.Restricted.readers a sz).pre
  post := steps a sz (fun r => .post (atReg 3 r)) (Focus.Guard.Restricted.readers a sz).post
  test := detector a sz _ (Focus.Guard.Restricted.readers a sz).probe
  tail := detector a sz _ (Focus.Guard.Restricted.readers a sz).finalTest
  probeMove := signal a sz (fun ctx => some (atReg 1 ctx))
  finalMove := signal a sz (fun _ => none)

def printer : Routed.Printer a (blocks a sz) := (indexed a sz).printer a (sizeGen a sz)

def monitor := Routed.schedule a (blocks a sz) (printer a sz)

theorem generates (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    let f := monitor a sz
    let pkt := (v,MatrixOracle.registered A v.keys)
    f.uniform.machine.emits i (serial true pkt) (f.uniform.time i) (Routed.words a (blocks a sz) i pkt) ∧
      f.build i A v = parseAt a sz i A v := by
  intro f pkt
  refine ⟨f.uniform.generates i pkt,?_⟩
  rw [MatrixOracle.Schedule.build_eq]
  rfl

def binary := Streamed.Target.convert (monitor a sz)

private theorem output_congr {V : ℕ → ℕ} (b c : Streamed.Target p U C V)
    (hc : b.readCache = c.readCache) (hw : b.words = c.words)
    (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    b.raw i A v = c.raw i A v ∧ b.build i A v = c.build i A v := by
  constructor
  · rw [b.raw_eq,c.raw_eq,hw,Streamed.Target.packet,Streamed.Target.packet,hc]
  · rw [b.build_eq,c.build_eq,hw]

/-- Equality of the output of the binary machines, including all moves
and delimiters. Their clocks and control state counts may differ. -/
theorem same_output (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i)) :
    (binary a sz).raw i A v = (Wide.binary a sz).raw i A v ∧
    (binary a sz).build i A v = (Wide.binary a sz).build i A v := by
  have h₁ : (binary a sz).readCache = true := rfl
  have h₂ : (Wide.binary a sz).readCache = true := rfl
  have f₁ : (binary a sz).words = Routed.words a (blocks a sz) := rfl
  have f₂ : (Wide.binary a sz).words = Routed.words a (blocks a sz) := rfl
  exact output_congr _ _ (h₁.trans h₂.symm) (f₁.trans f₂.symm) i A v

variable {X : Type} (base : X → Ietf.Primitives)

theorem corresponds (i : ℕ) : MatrixOracle.Corresponds a (monitor a sz) base i :=
  Routed.corresponds a _ base i (printer a sz) (checked a sz base i)

theorem binary_corresponds (i : ℕ) : Streamed.Corresponds a base i (binary a sz) :=
  Streamed.convert_corresponds a base i _ (corresponds a sz base i)

/-- The costs include the source machine and its primitive operations,
the token printer, binary expansion, verification, and execution. -/
theorem preservation (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    (∀ i, MatrixOracle.Corresponds a (monitor a sz) base i) ∧
    (∀ i, Streamed.Corresponds a base i (binary a sz)) ∧
    (∀ i T pk, Source.Priced T (a.operations i) ((a.fromMachine i T).play pk)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (MatrixOracle.time sz a (monitor a sz) l) ∧
      Poly (MatrixOracle.space sz a (monitor a sz) l)) ∧
    (Poly (Streamed.time sz a (binary a sz) l) ∧ Poly (Streamed.space sz a (binary a sz) l)) :=
  ⟨corresponds a sz base, binary_corresponds a sz base, fun i => generatedSource a i,
    a.preservation sz.polynomial.1, MatrixOracle.bounds sz a _ _ h, Streamed.bounds sz a _ _ h⟩

open BitContract (size Allowed ceiling)

/-- Pointwise bound using the six actual machine sizes and clocks.
The scale is expanded in bit lengths by `BitContract.lengths_only`. -/
theorem bit_limits (i : ℕ) (x : X) (T : Table p) (v : Shared.Input p (U i) (C i))
    (mode : Public.Mode) :
    let m := binary a sz
    let cap := Meter.limit (size (caps:=C) a i) (Meter.total a sz m i)
    setupTest a C i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (m.code (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l, Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
      setupTime sz a i + m.runTime (probes a i) i l j A z ≤ cap.time ∧
      setupSpace sz a i + m.allocated i (probes a i) l ≤ cap.space :=
  ⟨Streamed.output_eq a base i _ (binary_corresponds a sz base i) x T v mode,
    Meter.bit_bound a sz _ i⟩

/-- A single polynomial witness works on every packet at every input
size for this fixed profile. -/
theorem fixed_limits :
    let m := binary a sz
    (∀ i, Streamed.Corresponds a base i m) ∧
    ∃ cs : List ℕ, ∀ i, Streamed.Machines sz a m cs i ∧
      ∀ l, Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
        let cap := ceiling (caps:=C) a (Streamed.allowance cs) i
        setupTime sz a i + m.runTime (probes a i) i l j A z ≤ cap.time ∧
        setupSpace sz a i + m.allocated i (probes a i) l ≤ cap.space := by
  intro m
  obtain ⟨cs,ok⟩ := Meter.fixed a sz m
  exact ⟨binary_corresponds a sz base,cs,
    fun i => ⟨ok i,fun l => Streamed.execution sz a m _ i l
      (Streamed.of_machines sz a m cs i (ok i))⟩⟩

end Restricted

end
end Frodo.Security.SeedOnly.UniformGate.Wide
