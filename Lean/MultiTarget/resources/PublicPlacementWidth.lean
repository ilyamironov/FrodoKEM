import PublicPhysical
import FreeWidthIndexed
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
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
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
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact
open PublicGen

/-! A unary width printer for the full indexed register. Reuse the
selector and detector expressions. The memory term is the sparse
register including its header and the last extra bit. -/
local notation "X" => PublicGen.ofFamily a sz

def placementExpr (p : Profile) : PublicGen.Expr :=
  let row := PublicGen.Expr.lit (rowBits p)
  let key := 1 + (Expr.seed + Expr.seed)
  let select := Expr.port + Expr.selector (2*Expr.q)
  let ports := Expr.u*Expr.out + 3*(Expr.hash+Expr.out)
  let reserve := Expr.u*Expr.field + Expr.tail
  let memory := Expr.port + Expr.span
  let work := (reserve+1) + (Expr.port+(memory+(Expr.port+3)))
  let hw := (key+row+Expr.slots) + ((1+Expr.addr)+(Expr.payload+(row+work)))
  select + (ports+hw)

def placeWidth := (placementExpr p).eval X j

private theorem memory_eq (p : Profile) (w q k : ℕ) :
    portWidth p + WideRead.span p w q (BitSparse.Packed.reserveSize p w q k) =
    WidePort.Sparse.wires (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
      (rowBits p) (Figure5LimitedEncoding.bits p) w q k := by
  unfold WidePort.Sparse.wires
  rw [← WidePort.Sparse.spare_bits p w k]
  exact BitSparse.Packed.exact_space p w q (BitSparse.Packed.spare p w k)

theorem placeWidth_eq :
    placeWidth a sz j = indexedBits p W U cap Q k₀ ℓ := by
  unfold indexedBits boardBits hardwareBits
  dsimp only
  rw [← memory_eq p W Q k₀]
  have h : Expr.span.eval X j = WideRead.span p W Q S := Expr.span_eq X j
  rw [← h]
  rfl

theorem placeWidth_le :
    indexedBits p W U cap Q k₀ ℓ ≤ placeWidth a sz j :=
  (placeWidth_eq a sz j).ge

def placeWidth_gen :
    Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (placeWidth a sz n) true) :=
  ((placementExpr p).gen X).generate

theorem placeWidth_poly : Poly (placeWidth a sz) :=
  ((placementExpr p).good (fixed_input X)).value


/-- The profile-dependent coefficient is a row bit count. Its unary
printer pays for all these bits, also when the profile varies. -/
theorem placement_price_poly {n : ℕ → ℕ} {x : ℕ → Input} (h : Stable n x) :
    Poly fun i => (placementExpr (x i).p).price (x i) (n i) := by
  have row : Poly fun i => rowBits (x i).p :=
    (((Poly.const 512).mul h.n).add (Poly.const 1025)).of_le
      (fun i => (MatrixOracle.BitContract.row_length (x i).p).le)
  have literal := MatrixOracle.Packed.Diagonal.constant (N:=n) (R:=fun _ => 0) 0 row
  have key := (1 + (Expr.seed + Expr.seed)).price_poly h
  have select := (Expr.port + Expr.selector (2*Expr.q)).price_poly h
  have ports := (Expr.u*Expr.out + 3*(Expr.hash+Expr.out)).price_poly h
  have work := ((Expr.u*Expr.field + Expr.tail + 1) +
    (Expr.port + ((Expr.port+Expr.span)+(Expr.port+3)))).price_poly h
  have left := (key.add literal).add (Expr.slots.price_poly h)
  have right := ((1+Expr.addr).price_poly h).add
    ((Expr.payload.price_poly h).add (literal.add work))
  exact select.add (ports.add (left.add right))

theorem placement_good {n : ℕ → ℕ} {x : ℕ → Input} (h : Stable n x) :
    MatrixOracle.Packed.Diagonal.Good n
      (fun i => ((placementExpr (x i).p).gen (x i)).generate) := by
  have b := placement_price_poly h
  exact ⟨h.users.index,b.of_le fun i => ((placementExpr (x i).p).fits (x i) (n i)).1,
    b.of_le fun i => ((placementExpr (x i).p).fits (x i) (n i)).2⟩
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free
