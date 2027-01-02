import PulsePoint
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Assembler (ins)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-! Generate a clock for a one-index printer by padding the common
input scan once and expanding each unary tick by a bounded amount.
The transition table still depends on the index. -/
open UniformCircuit.Routine.Gen
abbrev Unary (f : ℕ → ℕ) :=
  Uniform (fun _ (_ : Unit) => []) (fun i _ => List.replicate (f i) true)

def burstGen {f : ℕ → ℕ} (g : Unary f) (r : ℕ) : Unary (fun n => f n * r) :=
  let v := g.flatMap (fun _ => List.replicate r true)
  ⟨v.machine,v.time,v.polynomial,fun n x => by
    have e (k : ℕ) : (List.replicate k true).flatMap (fun _ => List.replicate r true) =
        List.replicate (k*r) true := by
      induction k with
      | zero => simp
      | succ k ih => rw [List.replicate_succ,List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm,
          List.replicate_add]
    rw [← e]; exact v.generates n x⟩

theorem burst_le {f : ℕ → ℕ} (g : Unary f) (r i : ℕ) :
    (burstGen g r).time i ≤ g.time i * (r+2) := by
  let t := Transducer.finite () (fun _ (_ : Bool) => ()) (fun _ _ => List.replicate r true)
  change g.time i * (t.width+2) ≤ _
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Finset.sup_le (s := Finset.univ) (f := fun _ : Unit × Bool => (List.replicate r true).length)
    (fun _ _ => (List.length_replicate ..).le)

namespace Backend
variable (b : Backend p)

def burst (i : ℕ) :=
  (Point.reader (Point.limit p U C i) (Point.table (u:=U) (c:=C) i (b.tape a sz i))).width + 2

theorem burst_bound (i : ℕ) : burst a sz b i ≤ b.tokens a sz i + 2 := by
  unfold burst Point.reader Transducer.finite
  apply Nat.add_le_add_right
  apply Finset.sup_le
  rintro ⟨x,_|(_|_)⟩ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  rcases x with _|y
  · exact Nat.zero_le _
  exact b.table_le a sz i y.val

theorem burst_poly : Poly (burst a sz b) :=
  ((b.lengths a sz).2.add (Poly.const 2)).of_le (burst_bound a sz b)

def timed (i : ℕ) : MatrixOracle.Schedule p U C (b.wires a sz) :=
  let gen := (inputMachine p sz).frame.withClock
  let k := Point.limit p U C i
  let _ := Point.finiteBuffer k
  let t := Point.reader k (Point.table (u:=U) (c:=C) i (b.tape a sz i))
  let v := gen.1.transduce t
  let words := (Point.print sz i (b.tape a sz i)).1
  let g : Uniform (fun _ => serial true) words :=
    ⟨v.machine,v.time,v.polynomial,fun n z => by
      change v.machine.emits n (serial true z) (v.time n) (Point.finish (Point.table (u:=U) (c:=C) i (b.tape a sz i)) (Point.save k (Point.raw n (serial true z))))
      rw [← Point.framed]; exact v.generates n z⟩
  ⟨true,words,g,widthGen a sz b.bits,burstGen gen.2 (t.width+2)⟩

theorem timed_clock :
    Poly (fun n => (timed a sz b n).uniform.time n) ∧
    Poly (fun n => (timed a sz b n).widthGen.time n) ∧
    Poly (fun n => (timed a sz b n).boundGen.time n) := by
  let gen := (inputMachine p sz).frame.withClock
  exact ⟨gen.1.polynomial.mul (burst_poly a sz b),(widthGen a sz b.bits).polynomial,
    (gen.2.polynomial.mul ((burst_poly a sz b).add (Poly.const 2))).of_le
      (fun n => burst_le gen.2 (burst a sz b n) n)⟩

theorem timed_output (i : ℕ) (v : Packet p (U i) (C i)) :
    (timed a sz b i).words i v = b.tape a sz i v := Point.at_index sz i _ v

theorem timed_control (i : ℕ) : 2^i ≤ (timed a sz b i).uniform.machine.states :=
  b.control a sz i

theorem timed_correct {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Corresponds a (timed a sz b i) base i := by
  have eq (A : MatrixOracle.Oracle p) :
      (timed a sz b i).build i A = b.parseAt a sz i A := by
    funext v
    rw [MatrixOracle.Schedule.build_eq,timed_output]
    rfl
  intro x
  rw [eq]
  exact b.corresponds a sz base i x

end Backend

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
