import WideReadBoard

/-! Run the two source-dependent tests on disjoint regions of the same
board. The final detector reads both answers and the retained source
on their original wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}
open Structural.Control StructPort.Route

variable (d : Rack p w u c q k n) (z : Packet p u c)
variable [NeZero u] (idx : Option ℕ) (ops : List (Opcode p)) (limit : ops.length ≤ q)

def ctrlOps (limit : ops.length ≤ q) :=
  Packed.gates (Packed.rows z) (Physical.emptyEntry p w) idx (2*q) ops
    (controller d z idx ops limit)

def trOps : List (Op p n) :=
  ((transform z w q k).emit (transformLayout d z) (Header p)).map Op.localGate

def endBits (w q k : ℕ) (v : domain p w u q k → Bool) :=
  (Packed.selector (Packed.rows z) (Physical.emptyEntry p w) idx (2*q) ops).eval
    (v ∘ history p w q k)

variable (h : Tape p) (T : Table p) (v : domain p w u q k → Bool) (b : Register p n)

/-- The destination is independent of the proof bounding the list. -/
def ctrlDst : Packed.EndPin p w u ↪ Fin n :=
  ⟨fun i => d.tmp (recv i),fun _ _ e => Sum.inl.inj (d.tmp.injective e)⟩

def trDst : Unit ↪ Fin n :=
  ⟨fun _ => d.tmp lane,fun _ _ _ => Subsingleton.elim _ _⟩

def afterCtrl := Hardware.add (ctrlDst d) b (endBits z idx ops w q k v)

def afterBoth :=
  Hardware.add (trDst d) (afterCtrl d z idx ops v b)
    (fun _ => (Shadow.total z (span p w q k)).eval v)

theorem ctrl_ok (limit : ops.length ≤ q) (clean : ∀ i, b.2 (d.tmp i) = false)
    (sig : b.2 ∘ d.src = v) :
    Fetch.Pull h T (ctrlOps d z idx ops limit) b (afterCtrl d z idx ops v b) := by
  intro ψ
  have eq := (control z idx ops w q).ok (controller d z idx ops limit) b
    (fun i => clean _) ψ
  have src : b.2 ∘ (controller d z idx ops limit).src = v ∘ history p w q k := by
    rw [← sig]; rfl
  rw [src] at eq
  rw [ctrlOps,Packed.gates,block_eq]
  exact eq

theorem ctrl_src : (afterCtrl d z idx ops v b).2 ∘ d.src = b.2 ∘ d.src :=
  read_away (ctrlDst d) _ (fun _ i => d.away i _) b _

theorem ctrl_other (j : Fin n) (ne : ∀ i, d.tmp (recv i) ≠ j) :
    (afterCtrl d z idx ops v b).2 j = b.2 j :=
  other (ctrlDst d) _ _ _ ne

theorem transform_ok (clean : ∀ i, b.2 (d.tmp i) = false)
    (sig : b.2 ∘ d.src = v) :
    Fetch.Pull h T (trOps d z) (afterCtrl d z idx ops v b) (afterBoth d z idx ops v b) := by
  intro ψ
  let s := afterCtrl d z idx ops v b
  have free (i) : s.2 ((transformLayout d z).tmp i) = false := by
    unfold s
    rw [ctrl_other]
    · exact clean _
    · intro j hj; cases d.tmp.injective hj
  have eq := (transform z w q k).ok (transformLayout d z) s free ψ
  have src : s.2 ∘ (transformLayout d z).src = v := (ctrl_src d z idx ops v b).trans sig
  rw [src] at eq
  rw [trOps,block_eq]
  exact eq

theorem stable (j : Fin n) (ne : d.tmp lane ≠ j)
    (other : ∀ i, d.tmp (recv i) ≠ j) :
    (afterBoth d z idx ops v b).2 j = b.2 j :=
  (Hardware.other (trDst d) _ _ j (fun _ => ne)).trans (ctrl_other d z idx ops v b j other)

theorem preserved_src (sig : b.2 ∘ d.src = v) :
    (afterBoth d z idx ops v b).2 ∘ d.src = v :=
  (read_away (trDst d) _ (fun _ i => d.away i _) _ _).trans
    ((ctrl_src d z idx ops v b).trans sig)

theorem lane_value (clean : ∀ i, b.2 (d.tmp i) = false) :
    (afterBoth d z idx ops v b).2 (d.tmp lane) = (Shadow.total z (span p w q k)).eval v := by
  have e : ∀ j, (afterCtrl d z idx ops v b).2 (trDst d j) = false := by
    intro j
    rw [ctrl_other]
    · exact clean _
    · intro i hi; cases d.tmp.injective hi
  exact congrFun (clear_read (trDst d) (afterCtrl d z idx ops v b)
    (fun _ => (Shadow.total z (span p w q k)).eval v) e) ()

theorem ctrl_value (clean : ∀ i, b.2 (d.tmp i) = false) (i : Packed.EndPin p w u) :
    (afterBoth d z idx ops v b).2 (d.tmp (recv i)) = endBits z idx ops w q k v i := by
  have e : ∀ j, trDst d j ≠ d.tmp (recv i) := by
    intro j h; cases d.tmp.injective h
  rw [afterBoth,Hardware.add,Hardware.other _ _ _ _ e]
  exact congrFun (clear_read (ctrlDst d) b (endBits z idx ops w q k v)
    (fun j => clean _)) i

theorem detector_free (clean : ∀ i, b.2 (d.tmp i) = false)
    (j : Room z w) :
    (afterBoth d z idx ops v b).2 ((detectorLayout d z).tmp j) = false := by
  rw [stable]
  · exact clean _
  · intro e; have := d.tmp.injective e; simp [lane,det] at this
  · intro i e; cases d.tmp.injective e

theorem detector_blank (blank : b.2 (d.dst ()) = false) :
    (afterBoth d z idx ops v b).2 ((detectorLayout d z).dst ()) = false := by
  exact (stable d z idx ops v b _ (Ne.symm (d.far _ _)) (fun _ => Ne.symm (d.far _ _))).trans blank

theorem detector_input (clean : ∀ i, b.2 (d.tmp i) = false)
    (sig : b.2 ∘ d.src = v) :
    (afterBoth d z idx ops v b).2 ∘ (detectorLayout d z).src = prepare k z idx ops v := by
  have raw := preserved_src d z idx ops v b sig
  funext j
  rcases j with i|i|i|i|i|i
  · exact ctrl_value d z idx ops v b clean i
  · exact congrFun raw (.inr i)
  · change (afterBoth d z idx ops v b).2 (d.tmp (reply i)) = false
    rw [stable]
    · exact clean _
    · intro e; have := d.tmp.injective e; simp [reply,lane] at this
    · intro j e; cases d.tmp.injective e
  · exact lane_value d z idx ops v b clean
  · exact congrFun raw (dirty p w q k)
  · exact congrFun raw (work p w q k i)

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
