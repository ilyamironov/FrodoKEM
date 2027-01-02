import SynthWrite
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize Step)
open Wide.Common (layout)
open Wide.Common.Direct (execute)
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ}
    (coin : Coins p t) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "H" => PrivateCoins.eval coin
local notation "E" => layout cx w q S l le
local notation "B" => 2*(q+q)+1
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c] (z : Packet p u c) (ok : BitRecord.Select.Aligned cx)
    (hk : SynthField.need p w ≤ k)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "K" => Stack p w u q k l
local notation "P" => Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)

/-- This unitary is the specification used to prove the action on
encoded histories. The emitted shared circuit uses the scan instead. -/
def ideal (o : Pulse.Output p w u) : Unitary J :=
  let U := front cx w q k l le coin T z ok hk o
  match o with
  | some (.select i ct,j) =>
    U.trans ((select V T G b₀ w d i ct j).physical (plus cx w q k l le))
  | _ => U

theorem pull (o : Pulse.Output p w u) (ψ : State J) (x : Label p w d)
    (hx : Physical.cost p w d x ≤ B) :
    ideal cx w q k l le coin T z ok hk o ψ ((E).label x) =
      front cx w q k l le coin T z ok hk o ψ ((E).label (update w coin T z o x)) := by
  rcases o with _|⟨op,j⟩
  · rfl
  cases op with
  | select i ct => exact (select V T G b₀ w d i ct j).at_label (plus cx w q k l le) _ x hx
  | _ => rfl

theorem ideal_ok (o : Pulse.Output p w u) (x : Label p w d)
    (hx : Physical.cost p w d x ≤ B) (y : Label p w d) (hy : Physical.cost p w d y ≤ B) :
    ideal cx w q k l le coin T z ok hk o (@EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) 1)
      ((E).label y) = output V T G b₀ d o (EuclideanSpace.single x 1) y := by
  rw [pull _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy]
  exact result _ _ _ _ _ _ _ _ _ _ _ _ x hx y hy

def place (x : F × J) : P := cleared p q (x.1,fun _ => false,x.2)

theorem place_inj : Function.Injective (place (p:=p) (u:=u) w q k l) := by
  rintro ⟨v,x⟩ ⟨u,y⟩ e
  exact Prod.ext (congrArg (fun t : P => t.2.2.1) e)
    (congrArg (fun t : P => t.2.2.2.2) e)

def body : Shared.Circuit p P :=
  .seq (((runFront cx w q k l le coin z ok hk).reserve (Val (addressWidth p) → Bool)).reserve
    (SynthScan.Scratch p M)) (scan cx w q k l le coin z hk)

theorem body_at (s : State (F × J)) (ψ : State P)
    (agree : ∀ a, ψ (place w q k l a) = s a) (v : F)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ B) :
    (body cx w q k l le coin z ok hk).run T ψ (place w q k l (v,(E).label x)) =
      act (fun r : F => ideal cx w q k l le coin T z ok hk (dec r)) s (v,(E).label x) := by
  rw [body,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,place,
    scan_at cx w q k l le coin T z ok hk _ v _ x hx,Shared.Circuit.reserve_run,
    Shared.Circuit.reserve_run,runFront_eq]
  conv_rhs => rw [act_apply,pull _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx]
  let φ : State J := WithLp.toLp 2 fun y => ψ (place w q k l (v,y))
  change front cx w q k l le coin T z ok hk (dec v) φ _ = _
  have eq : φ = WithLp.toLp 2 (fun y => s (v,y)) := by
    ext y
    exact agree (v,y)
  rw [eq]
  rfl

def ready (f : J → F) : Unitary P :=
  act (fun _ : SynthScan.Scratch p M => act (fun _ : D =>
    load (fun y : QROM.Word (rowBits p) × J => f y.2)))

theorem load_at (f : J → F) (s : State (F × J)) (ψ : State P)
    (agree : ∀ a, ψ (place w q k l a) = s a) (a : F × J) :
    ready w q k l f ψ (place w q k l a) = load f s a :=
  agree (shift f a)

def circuit (f : J → F) : Shared.Circuit p P :=
  .seq (.fixed (ready w q k l f))
    (.seq (body cx w q k l le coin z ok hk) (.fixed (ready w q k l f).symm))

theorem circuit_at (f : J → F) (s : State (F × J)) (ψ : State P)
    (agree : ∀ a, ψ (place w q k l a) = s a)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ B) :
    (circuit cx w q k l le coin z ok hk f).run T ψ
      (place w q k l (clean _ ((E).label x))) =
    dispatch f (fun r : F => ideal cx w q k l le coin T z ok hk (dec r))
      s (clean _ ((E).label x)) := by
  have backwards (v : State P) (a : F × J) :
      (ready w q k l f).symm v (place w q k l a) = v (place w q k l (shift f a)) := by
    have e := congrArg (fun t : State P => t (place w q k l (shift f a)))
      ((ready w q k l f).apply_symm_apply v)
    change (ready w q k l f).symm v (place w q k l (shift f (shift f a))) = _ at e
    rw [twice f a] at e
    exact e
  have back (v : State (F × J)) (a : F × J) : (load f).symm v a = v (shift f a) := by
    rw [load,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  simp only [circuit,Shared.Circuit.run,dispatch,LinearIsometryEquiv.trans_apply,
    backwards,back]
  exact body_at cx w q k l le coin T z ok hk _ _ (load_at w q k l f s ψ agree)
    (shift f (clean _ ((E).label x))).1 x hx

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
