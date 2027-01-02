import MonitorLegacyBound

/-! Pointwise bounds on the original schedule itself. The serial emitter
pays at least the storage of the token emitter, even for a large alphabet.
The conversion preserves the token clock and the private seed capacity. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 420
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
open BitContract (Allowed)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
variable {U W C V : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  (s : MatrixOracle.Schedule p U C V)

private theorem dominates (i t l : ℕ) :
    let b := Streamed.Target.convert s
    s.time i t l ≤ b.time i t l ∧ s.space i t l ≤ b.space i t l := by
  intro b
  have expand := Streamed.Target.expansion s i
  have clock : s.uniform.time i ≤ b.output.time i := by
    rw [expand.2.1]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have emit : s.uniform.time i + s.widthGen.time i + s.boundGen.time i ≤ b.printTime i :=
    Nat.add_le_add_right (Nat.add_le_add_right (clock.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 14))) _) _
  have mem : s.uniform.space i (s.inputLen i) ≤ b.output.space i (s.inputLen i) := by
    have bits : symbolWidth (Token p) ≤ Demand.Binary.stride p := BitContract.token_width p
    have hs : s.uniform.machine.states ≤ b.output.machine.states := by
      rw [expand.1]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hw := Nat.mul_le_mul_right (s.uniform.time i) (Nat.succ_le_succ bits)
    rw [← expand.2.1] at hw
    unfold Uniform.space Machine.space
    refine Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ hs) (Nat.mul_le_mul_left _ ?_))
      (hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 clock) _
  have store : s.uniform.space i (s.inputLen i) + s.widthGen.space i 0 +
      s.boundGen.space i 0 ≤ b.printSpace i :=
    Nat.add_le_add_right (Nat.add_le_add_right mem _) _
  have front : s.frontend i ≤ b.frontend i := by
    unfold MatrixOracle.Schedule.frontend Streamed.Target.frontend
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right emit _) _) _) _) _) _) _
  have bank : s.bank i ≤ b.bank i := by
    unfold MatrixOracle.Schedule.bank Streamed.Target.bank
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right store _) _) _) _) _) _
  exact ⟨Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right front _) _) _) _,
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right bank _) _) _⟩

theorem schedule_bounds (i l : ℕ) (hl : Allowed (probes a i) l) :
    let b := Streamed.Target.convert s
    let M := radius a sz b i
    setupTime sz a i + s.time i (probes a i) l ≤ 910*M^7 ∧
    setupSpace sz a i + s.space i (probes a i) l ≤ 480*M^5 := by
  intro b M
  have hp : 14 ≤ M := by
    have hs : BitContract.size (caps:=C) a i ≤ M := le_max_left _ _
    unfold BitContract.size BitContract.scale rowPrice addressBits at hs
    omega
  have pos : 1 ≤ M := by omega
  have hw : 2^l ≤ M :=
    (BitContract.window _ _ hl).trans ((show 2*(2*probes a i+1) ≤ BitContract.size (caps:=C) a i
      by unfold BitContract.size BitContract.scale; omega).trans (le_max_left _ _))
  have hc : pass (b.clock i) ≤ M := pass_clock a sz s i M le_rfl
  obtain ⟨start,localRate,hash,room⟩ := setup_bound a sz b i l M hl le_rfl hc
  obtain ⟨t,r⟩ := dominates s i (probes a i) l
  refine ⟨(Nat.add_le_add_left t _).trans ?_,(Nat.add_le_add_left r _).trans room⟩
  have h15 := Nat.pow_le_pow_right pos (show 1 ≤ 5 by decide)
  simp only [pow_one] at h15
  have h37 := Nat.pow_le_pow_right pos (show 3 ≤ 7 by decide)
  have hh : b.bound i l + 2*2^l ≤ 3*M^2 := by
    have h := Nat.mul_le_mul (show 2*2^l-1 ≤ 2*M by omega) hc
    have mh := Nat.mul_le_mul_right M hp
    rw [show 2*M*M = 2*M^2 by ring] at h
    rw [← pow_two M] at mh
    unfold Streamed.Target.bound
    omega
  have unit : unitCost p (probes a i) (V i) (b.bound i l) ≤ 147*M^5 := by
    unfold unitCost
    omega
  change setupTime sz a i + b.time i (probes a i) l ≤ _
  rw [Streamed.Target.time,←Nat.add_assoc]
  have charge := Nat.mul_le_mul hh unit
  rw [show 3*M^2*(147*M^5) = 441*M^7 by ring] at charge
  have h47 := Nat.pow_le_pow_right pos (show 4 ≤ 7 by decide)
  have h34 := Nat.mul_le_mul_right (M^3) hp
  rw [show M*M^3 = M^4 by ring] at h34
  omega

variable [LinearOrder (Derive p)] [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-- The original semantic contract and the explicit execution and memory
bounds hold on one schedule, including the unamplified case. -/
theorem token_bounds {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    let f := monitor a sz
    let M := radius a sz (binary a sz) i
    MatrixOracle.Corresponds a f base i ∧
    ∀ l, Allowed (probes a i) l →
    ∀ A v (j : Fin (2^l)) (_ : Coins p (f.bound i l)),
      setupTime sz a i + f.runTime (probes a i) i l j A v ≤ 910*M^7 ∧
      setupSpace sz a i + f.allocated i (probes a i) l ≤ 480*M^5 := by
  intro f M
  refine ⟨corresponds a sz base i,?_⟩
  intro l hl A v j seed
  obtain ⟨t,r⟩ := schedule_bounds a sz f i l hl
  obtain ⟨time,space⟩ := f.limits i (probes a i) l A v j seed
  rw [MatrixOracle.Schedule.runTime_eq]
  exact ⟨(Nat.add_le_add_left time _).trans t,(Nat.add_le_add_left space _).trans r⟩

end
end Frodo.Security.SeedOnly.UniformGate.Wide.Restricted
