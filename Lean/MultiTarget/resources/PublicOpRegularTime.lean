import PublicGenStart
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
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates plan_anyOf)
open Source.Adaptive
open Source.Adaptive.Readout
open Source.Adaptive.Readout.Packed.Tick (Channel signal running Triple)
open Source.Adaptive.Readout.Hardware (Device)
open Control.Structural (Pass advance)
open Formula (Item)
namespace Reg
variable {p : Profile} {w u c b k : ℕ}

/-! Numeric coordinates of the replay clock, in the same order as the
physical input. An advanced boot becomes off, and the other phase
addresses decrease by one, saturating at zero. -/

def phaseAt (b h : ℕ) := h / ((b+1)*(b+1))
def tickAt (b h : ℕ) := h % ((b+1)*(b+1)) / (b+1)
def recordAt (b h : ℕ) := h % ((b+1)*(b+1)) % (b+1)
def later (b n : ℕ) := if n = b+2 then 0 else n-1

theorem phaseAt_eq (t : Pulse.Time b) : phaseAt b (Rank.position t) = Rank.position t.1 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,phaseAt] using (split_rank t.1 t.2).1

private theorem tail_eq (t : Pulse.Time b) : Rank.position t % ((b+1)*(b+1)) = Rank.position t.2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using (split_rank t.1 t.2).2

theorem tickAt_eq (t : Pulse.Time b) : tickAt b (Rank.position t) = t.2.1.val := by
  rw [tickAt,tail_eq]
  simpa only [Fintype.card_fin,Rank.position_fin] using (split_rank t.2.1 t.2.2).1

theorem recordAt_eq (t : Pulse.Time b) : recordAt b (Rank.position t) = t.2.2.val := by
  rw [recordAt,tail_eq]
  simpa only [Fintype.card_fin,Rank.position_fin] using (split_rank t.2.1 t.2.2).2

theorem phase_eq (a : Pulse.Phase b) : Pulse.encode b (Pulse.phase a) = a := by
  rcases a with ⟨_|_,_|j⟩ <;> simp [Pulse.encode,Pulse.phase,Pulse.stopAt,Fin.ext_iff]
  all_goals omega

theorem later_eq (a : Pulse.Phase b) :
    later b (Rank.position a) = Rank.position (Pulse.encode b (Control.Structural.advance (Pulse.phase a))) := by
  rcases a with ⟨_|_,_|⟨_|n,hn⟩⟩ <;>
    simp [later,Pulse.encode,Pulse.phase,Pulse.stopAt,Control.Structural.advance,
      Fintype.card_option,Fintype.card_fin] <;> (try split_ifs) <;> omega

def carry (b j h steps depth : ℕ) (adv : Bool) :=
  let a := if adv then later b (phaseAt b h) else phaseAt b h
  decide (j = min (recordAt b h + depth) b + (b+1) * min (tickAt b h - steps) b +
    ((b+1)*(b+1))*a)

theorem run_bit (j : Channel p w u b) (t : Pulse.Time b) :
    decide (Rank.position j = Rank.position t) = running t j := by
  apply Bool.eq_iff_iff.mpr
  cases j with
  | inl r =>
    rw [running,decide_eq_true_eq,decide_eq_true_eq,Rank.position_inl]
    exact ⟨fun e => (Rank.enum _).symm.injective (Fin.ext e),congrArg Rank.position⟩
  | inr y =>
    rw [running,decide_eq_true_eq,Rank.position_inr, Bool.false_eq_true]
    exact iff_false_intro (Nat.ne_of_gt (lt_of_lt_of_le (Rank.position_lt t) (Nat.le_add_right ..)))

theorem carry_eq (j : Channel p w u b) (t : Pulse.Time b) (steps depth : ℕ) (adv : Bool) :
    carry b (Rank.position j) (Rank.position t) steps depth adv =
      running (Pulse.clock b (if adv then Control.Structural.advance (Pulse.phase t.1) else Pulse.phase t.1)
        (t.2.1.val - steps) (t.2.2.val + depth)) j := by
  rw [← run_bit]
  cases adv <;>
    simp only [carry,phaseAt_eq,tickAt_eq,recordAt_eq,Bool.false_eq_true,ite_true,ite_false,
      Pulse.clock, Rank.position_pair,Fintype.card_prod,Fintype.card_fin,Rank.position_fin,
      Pulse.stopAt,phase_eq,later_eq]

variable (x : Input) {d : ℕ}
    {s v h y : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
def phaseRead (time : Counter In d h) :
    Counter In d (fun i z r => phaseAt (4*x.q i) (h i z r)) :=
  let e := (clockLimit x d).add (Counter.const 1)
  time.div (e.mul e)

def tickRead (time : Counter In d h) :
    Counter In d (fun i z r => tickAt (4*x.q i) (h i z r)) :=
  let e := (clockLimit x d).add (Counter.const 1)
  (time.mod (e.mul e)).div e

def recordRead (time : Counter In d h) :
    Counter In d (fun i z r => recordAt (4*x.q i) (h i z r)) :=
  let e := (clockLimit x d).add (Counter.const 1)
  (time.mod (e.mul e)).mod e

def laterRead (p : Counter In d h) :
    Counter In d (fun i z r => later (4*x.q i) (h i z r)) :=
  ((Read.same p ((clockLimit x d).add (Counter.const 2))).chooseCounter
    (Counter.const 0) (p.sub (Counter.const 1))).congr
    (by intros; simp only [later,decide_eq_true_eq])

def carryRead (idx : Counter In d v) (time : Counter In d h) (steps depth : ℕ) (adv : Bool) :
    Read In d (fun i z r => carry (4*x.q i) (v i z r) (h i z r) steps depth adv) :=
  let b := clockLimit x d
  let e := b.add (Counter.const 1)
  let p := phaseRead x time
  let a := (Read.const adv).chooseCounter (laterRead x p) p
  let u := ((recordRead x time).add (Counter.const depth)).minimum b
  let j := ((tickRead x time).sub (Counter.const steps)).minimum b
  Read.same idx ((u.add (e.mul j)).add ((e.mul e).mul a))

end Reg
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
