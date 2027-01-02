import PackedDetector
import BitSparseBlocks
import MatFetchAll

/-! The detector is compiled once per shape. Its inputs may be entangled
with other registers. These column equalities require only clean scratch
and the specified bit values on the input pins. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.PackedDetector
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Bennett PrivateCoins Assembly MatrixOracle
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}

open QuantumChallengeCell RewindAmplify Wire Routed
open Structural.Control StructPort.Route

def queried (a : Figure5QuantumCPA.Addr p) : Cut p w → Labels p
  | .transform => laneLabels a
  | .request z => z
  | _ => ⟨none,none⟩

def target : Cut p w → Option (Fin (w+1))
  | .result j => some j
  | _ => none

def bundle (V : View p u c) (m : Slot u c → Field p) (b : Field p)
    (x : Physical.Label p w n) (r : Cut p w) : Input p u c w → Bool :=
  let y := Control.visible _ _ n x
  wires V m (queried (y.2.1.1 0) r) b y.1 (target r) y.2.1.2.2.2

theorem result_ok (V : View p u c) (m : Slot u c → Field p) (b : Field p)
    (x : Physical.Label p w n) (r : Cut p w) :
    (circuit p u c w).eval (bundle V m b x r) = result V m b x r := by
  have no : mark V m ⟨none,none⟩ = false := by
    apply Bool.eq_false_iff.mpr
    simp [mark,matchAt]
  unfold bundle
  rw [circuit_ok]
  cases r <;> simp [queried,target,result,evaluate,no]

abbrev layout (p : Profile) (u c w n : ℕ) :=
  Hardware.Wiring (Input p u c w) Unit (Fin ((circuit p u c w).nodes + 1)) n

def gates (d : layout p u c w n) : List (Op p n) :=
  ((circuit p u c w).device.emit d (Header p)).map Op.localGate

theorem length_le (d : layout p u c w n) :
    (gates d).length ≤ 6 * nodes p u c w + 1 := by
  rw [gates,List.length_map,←circuit_nodes,←Bennett.Formula.device_gates]
  exact Hardware.Device.length _ _ _

theorem primitives (d : layout p u c w n) (q : ℕ) :
    blockPhysical q (gates d) ≤ 6 * nodes p u c w + 2 := by
  have l := length_le d
  rw [gates,List.length_map] at l
  rw [gates,physical_eq,price_eq ((circuit p u c w).device.plain d _)]
  omega

theorem workspace (p : Profile) (u c w : ℕ) :
    (circuit p u c w).device.space =
      (2*(1+(u*c+1)*A p) + 2*F p + 2*(w+1)) + (1 + (nodes p u c w + 1)) := by
  rw [Hardware.Device.space,inputs,Bennett.Formula.device_bits,circuit_nodes]

theorem pull (d : layout p u c w n) (h : Tape p) (T : Table p)
    (x : Register p n) (clean : ∀ j, x.2 (d.tmp j) = false) :
    Fetch.Pull h T (gates d) x
      (x.1,Physical.HeaderGate.put x.2 (d.dst ()) ((circuit p u c w).eval (x.2 ∘ d.src))) := by
  intro ψ
  have eq := (circuit p u c w).device.ok d x clean ψ
  rw [Bennett.Formula.put_unit] at eq
  rw [gates,block_eq]
  exact eq

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users l) cap) (h : Tape p) (T : Table p)
    (m : Slot (users l) cap → Field p)

def signals (i : Option ℕ) (x : Physical.Label p (work l) n) :=
  let v := Stage.context z h T
  bundle v m (Classical.arbitrary _) x
    (Packed.resolve v (Packed.select (Packed.rows z) (output a l z.1.keys) i x))

theorem agree (i : Option ℕ) (x : Physical.Label p (work l) n) :
    (circuit p (users l) cap (work l)).eval (signals a l cap z h T m i x) = true ↔
    Control.Structural.test m (Joint.programs a l cap z h T).tree n i x := by
  unfold signals
  rw [result_ok]
  exact Packed.checked_iff a l cap z h T m i x

variable {s : ℕ}

theorem read_column (d : layout p (users l) cap (work l) (s+1))
    (last : d.dst () = Fin.last s) (i : Option ℕ) (x : Physical.Label p (work l) n)
    (pre : List (Op p (s+1))) (b r : Register p (s+1))
    (load : Fetch.Pull h T pre b r)
    (clean : ∀ j, r.2 (d.tmp j) = false) (clear : r.2 (d.dst ()) = false)
    (sig : r.2 ∘ d.src = signals a l cap z h T m i x) (y : Register p (s+1))
    (hy : prepared (Assembly.gate h T (block (pre ++ gates d))) b y ≠ 0) :
    y.2 (Fin.last s) = true ↔
    Control.Structural.test m (Joint.programs a l cap z h T).tree n i x := by
  have eq := (load.next (pull d h T r clean)).start
  rw [eq] at hy
  let v := (circuit p (users l) cap (work l)).eval (r.2 ∘ d.src)
  have yy : y = (r.1,Physical.HeaderGate.put r.2 (d.dst ()) v) := by
    by_contra ne
    unfold v at ne
    exact hy (by simp [Loader.vector,ne])
  rw [yy,← last]
  change Physical.HeaderGate.put _ _ _ _ = _ ↔ _
  rw [Physical.HeaderGate.put_here,clear,Bool.false_xor]
  unfold v
  rw [sig,agree]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.PackedDetector
