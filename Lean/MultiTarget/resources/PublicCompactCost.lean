import PublicCompact
import PublicSeriesCost
import PublicDirectoryAccess
import PublicBitEnvelope
import PublicGen
import FreeScriptIndexed
import FreeBody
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
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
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

namespace Compact
open PublicGen
open PublicGen.Series
open Figure5LimitedEncoding (bits)
open SHAKEMatrix
open Primitive (depth)
variable (r x y : ℕ → ℕ)
def level (i : ℕ) := depth (users i) (a.uniform.time i) (r i)
local notation "D" => level a r
local notation "M" => Assembly.Script.compile (run a sz j z) (Q+Q)

def readingTime (j : ℕ) :=
  Series.totalTime a sz D j + 9*Series.bitBound a sz j + Series.accessTime a sz j

def readingSpace (j : ℕ) :=
  Series.totalSpace a sz D j + 2*Series.bitBound a sz j + Series.accessSpace a sz j

def time (j : ℕ) := readingTime a sz r j +
  Primitive.charge p (widths j) (users j) (caps j) (a.uniform.time j) (r j) (x j) (y j)

def space (j : ℕ) := readingSpace a sz r j +
  Primitive.space p (widths j) (users j) (caps j) (a.uniform.time j) (r j)

def readingWork :=
  let blob := Series.packets a sz j (MatrixOracle.serial true z)
  Series.spent a sz D j z + Split.time p (Series.keys Q).length blob + Series.accessSpent a sz j z

def readingBits :=
  let blob := Series.packets a sz j (MatrixOracle.serial true z)
  Series.live a sz D j z + ((Split.split p (Series.keys Q).length blob).flatten.length +
    (Series.keys Q).length) + Series.accessLive a sz j z

theorem readers :
    readingWork a sz j z r ≤ readingTime a sz r j ∧ readingBits a sz j z r ≤ readingSpace a sz r j := by
  obtain ⟨ft,fs⟩ := Series.framing a sz j z
  obtain ⟨atime,aspace⟩ := Series.access_charged a sz j z
  obtain ⟨st,ss⟩ := Series.charged a sz D j z
  exact ⟨Nat.add_le_add (Nat.add_le_add st ft) atime, Nat.add_le_add (Nat.add_le_add ss fs) aspace⟩

theorem charged (h : Tape p) (i : ℕ) (hi : i ≤ r j) :
    readingWork a sz j z r + (Primitive.setup p U Q (r j) +
      ((((M).atTape h).execute i).charge (x j) (y j) +
        depth U Q i * Primitive.rate p U Q (r j) - depth U Q i * y j)) ≤ time a sz r x y j := by
  rw [run_eq]
  exact Nat.add_le_add (readers a sz j z r).1 (Free.charged a j cap z (r j) (x j) (y j) h i hi)

theorem live :
    readingBits a sz j z r +
      (Storage.bits ((MatrixOracle.Port.Addr p × (Fin U → MatrixOracle.Matrix p) ×
        Coins p (D j)) × Assembly.Joint (Q+Q) Z) +
        ((bits p)^3+1) + Horner.scratch p (2*D j)) ≤ space a sz r j :=
  Nat.add_le_add (readers a sz j z r).2 (Free.live a j cap (r j))

theorem preservation {X : Type} (base : X → Ietf.Primitives)
    (hr : Poly r) (hx : Poly x) (hy : Poly y) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz i)) ∧
    (Poly a.time ∧ Poly a.space) ∧ Poly (time a sz r x y) ∧ Poly (space a sz r) := by
  obtain ⟨pu,pc⟩ := sz.polynomial
  obtain ⟨pt,ps,_⟩ := Primitive.polynomial («P»:=fun _ => p) a.width_poly pu pc
    a.uniform.polynomial hr hx hy (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _)
  obtain ⟨st,ss⟩ := Series.total_poly a sz (Primitive.depth_poly pu a.uniform.polynomial hr)
  obtain ⟨atime,aspace⟩ := Series.access_poly a sz
  have hb := Series.bits_poly a sz
  exact ⟨fun i => corresponds a sz i base,a.preservation pu,
    ((st.add ((Poly.const 9).mul hb)).add atime).add pt,
    ((ss.add ((Poly.const 2).mul hb)).add aspace).add ps⟩
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
