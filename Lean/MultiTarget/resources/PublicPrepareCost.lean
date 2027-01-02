import PublicGen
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
set_option maxHeartbeats 145000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Direct generation of preparation rows. The two public scripts handle
probe and terminal addresses, respectively. Their only additional work
input is one unary index. We charge its encoding, both machine bounds,
the complete bit decoder, the physical operations and oracle workspace. -/
namespace Prepare
open UniformCircuit.Routine.Streaming
open Structural.Control StructPort.Route
open Source.Adaptive
open SynthReader (recover recover_bits bits bits_le cap charge)
open WideRead.Board (prepareOps operations)

variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [∀ i, NeZero (U i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "K" => Expr.K X
local notation "N" i:max => Loader.width X i + 1
local notation "T" i:max => operations p (W i) (U i) (C i) (Q i)

abbrev Scripts :=
  ∀ probe : Bool, Script (PacketBits p U C) 1 (fun i z r =>
    bits (prepareOps (W i) (Q i) (K i) z (if probe then some (atReg 0 r) else none)
      (a.code i z.1.keys) (a.uniform.length i z.1.keys)))

def reserve (q : ℕ) := 4*q+1
def probe {q : ℕ} (j : Fin (SynthReader.Detector.count q)) := decide (j.val < q+q)

theorem address_spec {q : ℕ} (j : Fin (SynthReader.Detector.count q)) :
    (if probe j then some (atReg 0 [j.val]) else none) = SynthReader.Detector.index j ∧
    (store [j.val] []).length ≤ reserve q := by
  constructor
  · simp only [probe,decide_eq_true_eq,SynthReader.Detector.index]
    rfl
  · have h := j.isLt
    simp only [Stack.stack_bits,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    unfold SynthReader.Detector.count at h
    unfold reserve
    omega

variable (m : Scripts a sz)
def budget (i : ℕ) := cap p (N i) (T i)
def print (i : ℕ) (raw : List Bool) (j : Fin (SynthReader.Detector.count (Q i))) : List Bool :=
  Stack.run (m (probe j)) i raw [j.val] (reserve (Q i))

def readRow (i : ℕ) (raw : List Bool) (j : Fin (SynthReader.Detector.count (Q i))) :=
  recover p (N i) (budget a sz i) (print a sz m i raw j)

variable (D : ℕ → ℕ) (i : ℕ) (z : Packet p (U i) (C i))
variable (j : Fin (SynthReader.Detector.count (a.uniform.time i)))

def row := prepareOps (W i) (Q i) (K i) z (SynthReader.Detector.index j) (a.code i z.1.keys)
  (a.uniform.length i z.1.keys)

theorem print_eq : print a sz m i (MatrixOracle.serial true z) j = bits (row a sz i z j) := by
  obtain ⟨hp,hR⟩ := address_spec j
  refine (Stack.run_eq (m (probe j)) i z [j.val] (reserve (Q i)) rfl hR).trans ?_
  rw [hp]
  rfl

theorem length : (row a sz i z j).length ≤ T i :=
  (SynthReader.Detector.before (W i) (Q i) (K i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys)).bound j

theorem bits_bound :
    (print a sz m i (MatrixOracle.serial true z) j).length ≤ budget a sz i := by
  rw [print_eq]
  exact bits_le _ (length a sz i z j)

theorem decoded :
    readRow a sz m i (MatrixOracle.serial true z) j =
      some (block (row a sz i z j), charge (row a sz i z j) (budget a sz i)) := by
  rw [readRow,print_eq]
  exact (recover_bits _ (Nat.succ_pos _) (bits_le _ (length a sz i z j))).1

theorem readRow_eq :
    readRow a sz m i (MatrixOracle.serial true z) j =
      (SynthReader.Detector.before (W i) (Q i) (K i) z (Readout.output a i z.1.keys)
        (Readout.output_le a i z.1.keys)).read j := by
  have same (ys : List (Source.Opcode p)) (hy : ys.length ≤ Q i) (e : ys = a.code i z.1.keys) :
      (SynthReader.Detector.before (W i) (Q i) (K i) z ys hy).read j =
      (SynthReader.Detector.before (W i) (Q i) (K i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys)).read j := by
    subst ys
    rfl
  rw [same (Readout.output a i z.1.keys) _ (a.generated i z.1.keys).2,
    SynthReader.Batch.correct,decoded]
  rfl


local notation "L" => Loader.input X
def time :=
  Stack.timeBound (m false) p i (reserve (Q i)) (N i) (T i) +
    Stack.timeBound (m true) p i (reserve (Q i)) (N i) (T i) +
    (Shadow.setup p (D i) + (Shadow.gateBound p (U i) (C i) (D i) +
      Readout.Packed.totalTime p (W i) (U i) (C i) (Q i)))

def space :=
  Stack.spaceBound (m false) p i (L i) (reserve (Q i)) (N i) (T i) +
    Stack.spaceBound (m true) p i (L i) (reserve (Q i)) (N i) (T i) +
    WideRead.Board.space p (W i) (U i) (C i) (Q i) (K i) (D i)

def spent :=
  let xs := row a sz i z j
  Stack.elapsed (m (probe j)) i [j.val] (reserve (Q i)) xs (T i) +
    (Shadow.setup p (D i) + blockPhysical (D i) xs)

def live :=
  let xs := row a sz i z j
  Stack.peak (m (probe j)) i (MatrixOracle.serial true z) [j.val] (reserve (Q i)) xs (T i) +
    (Shadow.setup p (D i) + (portWidth p + (N i)) + (portWidth p + 1) +
      Horner.scratch p (2 * D i))

private theorem side (b : Bool) (f : Bool → ℕ) : f b ≤ f false + f true := by
  cases b
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

theorem charged : spent a sz m D i z j ≤ time a sz m D i ∧ live a sz m D i z j ≤ space a sz m D i := by
  obtain ⟨ht,hs⟩ := Stack.bounded (m (probe j)) i (MatrixOracle.serial true z) [j.val]
    (reserve (Q i)) (L i) (row a sz i z j) (T i) (serial_exact true z).le
    (address_spec j).2 (Nat.succ_pos _) (length a sz i z j)
  exact ⟨Nat.add_le_add (ht.trans (side (probe j) (fun b =>
      Stack.timeBound (m b) p i (reserve (Q i)) (N i) (T i))))
    (Nat.add_le_add_left (WideRead.Board.front_cost (W i) (Q i) (K i) z
      (SynthReader.Detector.index j) (a.code i z.1.keys) (a.uniform.length i z.1.keys) (D i)) _),
    Nat.add_le_add (hs.trans (side (probe j) (fun b =>
      Stack.spaceBound (m b) p i (L i) (reserve (Q i)) (N i) (T i))))
      (WideRead.Board.space_bound (p:=p) (u:=U i) (c:=C i) (W i) (Q i) (K i) (D i))⟩

theorem polynomial {D : ℕ → ℕ} (hD : Poly D) :
    Poly (time a sz m D) ∧ Poly (space a sz m D) ∧ Poly (budget a sz) := by
  have h := fixed_input X
  have hw : Poly (fun i => N i) := Loader.width_poly h
  have ht : Poly (fun i => T i) := (Expr.ops.good h).value
  have hR : Poly fun i => reserve (Q i) :=
    ((Poly.const 4).mul h.depth.value).add (Poly.const 1)
  have hL : Poly L := Loader.input_poly h
  obtain ⟨ft,fs⟩ := Stack.cost_poly (m false) p hL hR hw ht
  obtain ⟨bt,bs⟩ := Stack.cost_poly (m true) p hL hR hw ht
  have hk : Poly (fun i => K i) := by
    simp only [← Expr.reserve_eq]
    exact (Expr.reserve.good h).value
  obtain ⟨pt,ps,_⟩ := WideRead.Board.varying (P:=fun _ => p) (U:=U) (C:=C) (W:=W) («Q»:=Q)
    h.users.value h.caps.value h.work.value h.depth.value hk hD
    (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _) (Poly.const _)
    (Poly.const _) (Poly.const _) (Poly.const _)
  have front : Poly fun i => Shadow.setup p (D i) + (Shadow.gateBound p (U i) (C i) (D i) +
      Readout.Packed.totalTime p (W i) (U i) (C i) (Q i)) :=
    pt.of_le fun _ => Nat.add_le_add_left (Nat.le_add_right _ _) _
  exact ⟨(ft.add bt).add front,(fs.add bs).add (ps.of_le fun _ => Nat.le_add_right _ _),
    SynthReader.cap_poly (P:=fun _ => p) hw ht (Poly.const _)⟩

end Prepare
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
