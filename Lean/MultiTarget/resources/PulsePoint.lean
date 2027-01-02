import PulseExecution
import RouteLimits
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
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

namespace Backend
variable {U W C : ℕ → ℕ} (b : Backend p) (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-! The finite printer used for a single index can emit this tape in
polynomially many transitions. Its number of control states is already
exponential, so this fact cannot supply a uniform space bound. -/
open UniformCircuit.Routine

def inputMachine (p : Profile) (sz : Sizes U C) :=
  Point.generate.uniform (fun n => @MatrixOracle.serial p (U n) (C n) true)
    (fun n => inputSize p (U n) (C n) + U n * (p.n*(p.n*p.d)))
    ((inputSize_poly p sz.polynomial.1 sz.polynomial.2).add (sz.polynomial.1.mul (Poly.const _)))
    (fun _ z => MatrixOracle.serial_exact true z)

theorem buffer_card (k : ℕ) : 2^k ≤ @Fintype.card (Point.Buffer k) (Point.finiteBuffer k) := by
  let _ := Point.finiteBuffer k
  let encode : Bits k → Point.Buffer k :=
    fun x => some ⟨List.ofFn x,by simp⟩
  have inj : Function.Injective encode := by
    intro x y h
    have g : List.ofFn x = List.ofFn y := congrArg Subtype.val (Option.some.inj h)
    exact List.ofFn_injective g
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem control (i : ℕ) : 2^i ≤ (b.atSize a sz i).uniform.machine.states := by
  let k := Point.limit p U C i
  let _ := Point.finiteBuffer k
  let m := (inputMachine p sz).frame.machine
  let d := Point.reader k (Point.table (u:=U) (c:=C) i (b.tape a sz i))
  have h : i ≤ k := Nat.le_add_right _ _
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ((buffer_card k).trans ?_)
  let f : Point.Buffer k → d.State m := fun v => Sum.inl (m.start,v)
  have inj : Function.Injective f := fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2
  exact Fintype.card_le_of_injective f inj

theorem space_floor (L : ℕ → ℕ) (i : ℕ) :
    2^i ≤ MatrixOracle.space sz a (b.atSize a sz i) L i := by
  have h := control b a sz i
  unfold MatrixOracle.space MatrixOracle.Schedule.space MatrixOracle.Schedule.memory
    MatrixOracle.Schedule.bank Uniform.space Machine.space
  omega

open private MatrixOracle.Printed.not_poly_two from MatLength
theorem point_space (L : ℕ → ℕ) :
    ¬ Poly (fun i => MatrixOracle.space sz a (b.atSize a sz i) L i) :=
  fun h => MatrixOracle.Printed.not_poly_two (h.of_le (space_floor b a sz L))

theorem table_le (i : ℕ) (bs : List Bool) :
    (Point.table (u:=U) (c:=C) i (b.tape a sz i) bs).length ≤ b.tokens a sz i := by
  by_cases eq : ∃ v : Packet p (U i) (C i), Point.raw i (serial true v) = bs
  · obtain ⟨v,rfl⟩ := eq
    have inj : Function.Injective (fun y : Packet p (U i) (C i) => Point.raw i (serial true y)) := by
      intro x y h
      apply MatrixOracle.serial_injective
      simpa [Point.raw] using h
    unfold Point.table
    rw [inj.extend_apply]
    exact b.stream_length a sz _ _
  · unfold Point.table
    rw [Function.extend_apply' _ _ _ eq]
    exact Nat.zero_le _

theorem emission_le (i : ℕ) :
    (Point.print sz i (b.tape a sz i)).2.time i ≤
      (inputMachine p sz).frame.time i * (b.tokens a sz i + 2) := by
  let k := Point.limit p U C i
  let f := Point.table (u:=U) (c:=C) i (b.tape a sz i)
  change (inputMachine p sz).frame.time i * ((Point.reader k f).width + 2) ≤ _
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  unfold Point.reader Transducer.finite
  apply Finset.sup_le
  rintro ⟨x,_|(_|_)⟩ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  rcases x with _|y
  · exact Nat.zero_le _
  · exact table_le b a sz i y.val

theorem transitions : Poly fun i => (Point.print sz i (b.tape a sz i)).2.time i :=
  (((inputMachine p sz).frame.polynomial).mul ((b.lengths a sz).2.add (Poly.const 2))).of_le
    (b.emission_le a sz)

theorem emits (i : ℕ) (v : Packet p (U i) (C i)) :
    (b.atSize a sz i).uniform.machine.emits i (serial true v)
      ((inputMachine p sz).frame.time i * (b.tokens a sz i + 2)) (b.tape a sz i v) := by
  let u := (Point.print sz i (b.tape a sz i)).2
  have eq := u.generates i v
  have le := b.emission_le a sz i
  rw [← b.emitted a sz i v]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le le
  rw [hl]
  exact u.machine.emits_more eq l

end Backend
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
