import PublicOpcodeRead
import PublicStackCost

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
set_option maxHeartbeats 220000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source (Cipher)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime rows)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
open Readout.Packed.Tick.Sweep (wires)
open SynthReader (recover recover_bits bits bits_le cap charge)
open SynthReader.Selector (row positive row_length fetchPair pair_correct)
local notation "N" => (fun i => wires p (W i) (U i) (C i) (Q i) (2*Q i))
local notation "T" => (fun i => Readout.Packed.Tick.time p (W i) (U i) (C i) (4*Q i) (Q i))
open Structural.Control StructPort.Route
local notation "L" => Loader.input (ofFamily a sz)
local notation "M" => stream a sz (complete a sz)

/-- The two machines print at the same public address. Each cost includes
preloading its three counters and decoding its output. Charge both physical
blocks, and reserve the shared hardware board once. -/
def pairTime (i : ℕ) :=
  Stack.timeBound (M false) p i (reserve (Q i)) (N i) (T i) +
    Stack.timeBound (M true) p i (reserve (Q i)) (N i) (T i) + 2*(T i+1)

def pairSpace (i : ℕ) :=
  Stack.spaceBound (M false) p i (L i) (reserve (Q i)) (N i) (T i) +
    Stack.spaceBound (M true) p i (L i) (reserve (Q i)) (N i) (T i) + (portWidth p + N i)

variable (i : ℕ) (z : Packet p (U i) (C i)) (j : Point (a.uniform.time i))
def pairRow := row (W i) (2*Q i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys)

theorem print_bits_le (back : Bool) :
    (print a sz back i (MatrixOracle.serial true z) j).length ≤ cap p (N i) (T i) := by
  rw [print_eq]
  exact bits_le _ (row_length ..)

def spentPair (tariff : ℕ) :=
  Stack.elapsed (M false) i (address j) (reserve (Q i)) (pairRow a i z false j) (T i) +
    Stack.elapsed (M true) i (address j) (reserve (Q i)) (pairRow a i z true j) (T i) +
    (blockPhysical tariff (pairRow a i z false j) + blockPhysical tariff (pairRow a i z true j))

def livePair :=
  Stack.peak (M false) i (MatrixOracle.serial true z) (address j) (reserve (Q i)) (pairRow a i z false j) (T i) +
    Stack.peak (M true) i (MatrixOracle.serial true z) (address j) (reserve (Q i)) (pairRow a i z true j) (T i) +
    (portWidth p + N i)

private theorem row_charged (back : Bool) :
    Stack.elapsed (M back) i (address j) (reserve (Q i)) (pairRow a i z back j) (T i) ≤
      Stack.timeBound (M back) p i (reserve (Q i)) (N i) (T i) ∧
    Stack.peak (M back) i (MatrixOracle.serial true z) (address j) (reserve (Q i)) (pairRow a i z back j) (T i) ≤
      Stack.spaceBound (M back) p i (L i) (reserve (Q i)) (N i) (T i) :=
  Stack.bounded (M back) i (MatrixOracle.serial true z) (address j) (reserve (Q i)) (L i) (pairRow a i z back j) (T i)
    (serial_exact true z).le (address_spec j).2.2.2 (positive ..) (row_length ..)

theorem spentPair_le (tariff : ℕ) : spentPair a sz i z j tariff ≤ pairTime a sz i := by
  unfold spentPair pairTime
  refine Nat.add_le_add (Nat.add_le_add (row_charged a sz i z j false).1 (row_charged a sz i z j true).1)
    ?_
  simp only [pairRow,row,ite_true,Bool.false_eq_true,ite_false]
  exact (SynthReader.Selector.primitive_bound (W i) (2*Q i) z (a.code i z.1.keys)
      (a.uniform.length i z.1.keys) j.1 j.2 tariff)

theorem livePair_le : livePair a sz i z j ≤ pairSpace a sz i :=
  Nat.add_le_add_right (Nat.add_le_add (row_charged a sz i z j false).2
    (row_charged a sz i z j true).2) _

theorem polynomial : Poly (pairTime a sz) ∧ Poly (pairSpace a sz) := by
  have h := fixed_input (ofFamily a sz)
  have hw : Poly N := ((Expr.selector (2*Expr.q)).good h).value
  have ht : Poly T := (Expr.sweep.good h).value
  have hR : Poly fun i => reserve (Q i) :=
    ((Poly.const 16).mul h.depth.value).add (Poly.const 7)
  have hL : Poly L := Loader.input_poly h
  obtain ⟨ft,fs⟩ := Stack.cost_poly (M false) p hL hR hw ht
  obtain ⟨bt,bs⟩ := Stack.cost_poly (M true) p hL hR hw ht
  exact ⟨(ft.add bt).add ((Poly.const 2).mul (ht.add (Poly.const 1))),
    (fs.add bs).add ((Poly.const (portWidth p)).add hw)⟩

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
