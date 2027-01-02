import SlimSeries
import PublicDirectoryCost
import PublicCompactCost
import PublicRegister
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

namespace Slim
open PublicGen
open Figure5LimitedEncoding (bits)
open SHAKEMatrix
open Primitive (depth)
local notation "F" => ofFamily a sz
local notation "gen" => PublicGen.Slim.printer a sz

/-- This evaluator reads the table produced by the smaller machine.
The source can emit no instructions at all. -/
def run : Assembly.Script p Z :=
  FromTable.run a sz j z (PublicGen.Slim.table a sz j (MatrixOracle.serial true z))

theorem run_eq : run a sz j z = executable a j cap z := by
  rw [run,PublicGen.Slim.table_eq,FromTable.run_eq,Generated.run_eq]

def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) : Assembly.Script p Z :=
  run a sz j (data,MatrixOracle.registered A data.keys)

theorem corresponds {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz j) := by
  have e : build a sz j = builder a j cap := funext fun _ => funext fun _ => run_eq a sz j _
  rw [e]
  exact Free.corresponds a j cap base

/-- Charge one printer, retain its output, split once and charge every
directory search and block decoder. No legacy generation is charged. -/
def frontTime (i : ℕ) :=
  (gen).time i + Expr.directoryTime.eval F i

def frontSpace (i : ℕ) :=
  (gen).space i (Loader.input F i) + Expr.directorySpace.eval F i

variable (r x y : ℕ → ℕ)
def time (i : ℕ) := frontTime a sz i +
  Primitive.charge p (widths i) (users i) (caps i) (a.uniform.time i) (r i) (x i) (y i)

def space (i : ℕ) := frontSpace a sz i +
  Primitive.space p (widths i) (users i) (caps i) (a.uniform.time i) (r i)

local notation "M" => Assembly.Script.compile (run a sz j z) (Q+Q)
local notation "data" => MatrixOracle.serial true z

theorem charged (h : Tape p) (i : ℕ) (hi : i ≤ r j) :
    (gen).time j + Series.spentParsing a sz j z + (Primitive.setup p U Q (r j) +
      ((((M).atTape h).execute i).charge (x j) (y j) +
        depth U Q i * Primitive.rate p U Q (r j) - depth U Q i * y j)) ≤ time a sz r x y j := by
  rw [run_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (Series.parsed_bounds a sz j z).1 _)
    (Free.charged a j cap z (r j) (x j) (y j) h i hi)

theorem live (k : ℕ) (hk : k ≤ (gen).time j) :
    ((gen).machine.run j data k).space + Series.liveParsing a sz j z +
      (Storage.bits ((MatrixOracle.Port.Addr p × (Fin U → MatrixOracle.Matrix p) ×
        Coins p (depth U Q (r j))) × Assembly.Joint (Q+Q) Z) +
        ((bits p)^3+1) + Horner.scratch p (2*depth U Q (r j))) ≤ space a sz r j :=
  Nat.add_le_add (Nat.add_le_add ((PublicGen.Slim.from_packet a sz j z).2 k hk)
    (Series.parsed_bounds a sz j z).2) (Free.live a j cap (r j))

theorem bit_limits (m : ℕ) (h : Expr.Covers F j m) :
    (PublicGen.Slim.packets a sz j data).length ≤ 771507843803455619250 * m^23 ∧
    frontTime a sz j ≤ (gen).time j + 59522434782328236572776638576828219571200 * m^44 ∧
    frontSpace a sz j ≤ (gen).space j (Loader.input F j) +
      14880608695582059107511921868297232353864 * m^44 := by
  rw [PublicGen.Slim.packets_eq]
  have e := Expr.directory_limit F j m h
  exact ⟨Series.output_length a sz j m z h,Nat.add_le_add_left e.1 _,Nat.add_le_add_left e.2 _⟩

theorem preservation {X : Type} (base : X → Ietf.Primitives)
    (hr : Poly r) (hx : Poly x) (hy : Poly y) :
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz i)) ∧
    (Poly a.time ∧ Poly a.space) ∧ Poly (time a sz r x y) ∧ Poly (space a sz r) := by
  obtain ⟨pu,pc⟩ := sz.polynomial
  obtain ⟨pt,ps,_⟩ := Primitive.polynomial («P»:=fun _ => p) a.width_poly pu pc
    a.uniform.polynomial hr hx hy (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _)
  obtain ⟨ft,fs⟩ := PublicGen.Slim.polynomial a sz
  have dt := (Expr.directoryTime.good (fixed_input F)).value
  have ds := (Expr.directorySpace.good (fixed_input F)).value
  exact ⟨fun i => corresponds a sz i base,a.preservation pu,
    (ft.add dt).add pt,(fs.add ds).add ps⟩

end Slim
end
end Frodo.Security.SeedOnly.UniformGate.Free
